// diff-speed-01-run-20261126: a faster drop-in for makefun-diff 1.0.0.
//
// The reference answers every case with the same patch makefun-diff 1.0.0
// produces: split both texts into lines, trim the common prefix and suffix,
// run Myers's greedy search (deletion wins a tie, no edge pruning), then
// render hunks with 3 lines of context on each side. This module keeps that
// exact rule and makes it fast in three ways:
//
//   1. Lines become small integers. Every distinct line text gets one id
//      from a Map, so the search compares integers instead of strings.
//      A bare last line (no trailing newline) is a different line from the
//      same text with a newline, so it gets its id from a separate band.
//   2. The search keeps its V arrays in flat Int32Arrays, one per edit
//      depth, instead of the reference's linked list of path objects: no
//      allocation per diagonal, and the backtrack reads the same layers.
//   3. The patch is built straight from the runs, pushing strings into one
//      array and joining once, without rebuilding line strings first.
//
// Only the two input texts are read; nothing is cached between cases.

const KEEP = 0;
const DEL = 1;
const INS = 2;

/** How many kept lines a hunk shows before and after each change run. */
const CONTEXT = 3;

/** A line id at or above this band is a bare last line (no trailing \n). */
const BARE_BAND = 0x40000000;

/**
 * One text, split into lines. `parts` holds the raw pieces between the
 * "\n" separators; `ids` holds one integer per line, so two lines are equal
 * exactly when their ids are equal. A trailing empty piece means the text
 * ends in a newline and is no line of its own.
 */
function splitLines(text, intern) {
  const parts = text.split('\n');
  const last = parts.length - 1;
  const hasBare = parts[last] !== '';
  const count = hasBare ? parts.length : last;
  const ids = new Int32Array(count);
  for (let i = 0; i < last; i++) {
    let id = intern.get(parts[i]);
    if (id === undefined) {
      id = intern.size;
      intern.set(parts[i], id);
    }
    ids[i] = id;
  }
  if (hasBare) {
    let id = intern.get(parts[last]);
    if (id === undefined) {
      id = intern.size;
      intern.set(parts[last], id);
    }
    ids[last] = id + BARE_BAND;
  }
  return { parts, ids, hasBare };
}

/** The text of line `i` of a split text, with its newline when it has one. */
function lineText(split, i) {
  if (i < split.parts.length - 1) return split.parts[i] + '\n';
  return split.parts[i];
}

/**
 * The edit script of the trimmed slices a and b, as runs of { kind, count }
 * in order. This is the reference's search, step for step: for d = 0, 1, ...
 * and each diagonal k from -d to d in steps of 2, the furthest point a path
 * of d edits reaches on k is one old line past the (d-1)-point on k - 1 (a
 * deletion) or one new line past the (d-1)-point on k + 1 (an insertion),
 * whichever lies further into the old text, the deletion when both reach
 * the same point; a move past either text's end is no candidate. From that
 * point the path follows every run of equal lines as far as it goes, and
 * the first path to reach both ends is the script.
 *
 * The layers are kept so the script can be read back: layers[d] is an
 * Int32Array holding, for each diagonal k of depth d, the old lines
 * consumed after that depth's snake, plus one (0 when the diagonal has no
 * path), at index k + d + 2, with a guard slot on each side so the inner
 * loop never checks a bound.
 */
function editRuns(a, b) {
  const n = a.length;
  const m = b.length;
  if (n === 0 && m === 0) return [];

  const layers = [];
  // Depth 0: the snake from the start.
  let layer = new Int32Array(5);
  let x = 0;
  let y = 0;
  while (x < n && y < m && a[x] === b[y]) {
    x++;
    y++;
  }
  layer[2] = x + 1;
  layers.push(layer);
  let foundD = -1;
  let foundK = 0;
  if (x >= n && y >= m) {
    foundD = 0;
  } else {
    outer: for (let d = 1; d <= n + m; d++) {
      const cur = new Int32Array(2 * d + 5);
      layers[d] = cur;
      const prev = layers[d - 1];
      for (let j = 0; j <= 2 * d; j += 2) {
        const k = j - d;
        const sDel = prev[j];
        const sIns = prev[j + 2];
        const canDel = sDel !== 0 && sDel - 1 < n;
        const canIns = sIns !== 0 && sIns - k - 2 < m;
        let xx;
        if (canDel && (!canIns || sDel >= sIns - 1)) {
          xx = sDel;
        } else if (canIns) {
          xx = sIns - 1;
        } else {
          continue;
        }
        let yy = xx - k;
        while (xx < n && yy < m && a[xx] === b[yy]) {
          xx++;
          yy++;
        }
        cur[j + 2] = xx + 1;
        if (xx >= n && yy >= m) {
          foundD = d;
          foundK = k;
          break outer;
        }
      }
    }
  }
  if (foundD < 0) throw new Error('diff-speed: the search ended without reaching both ends');

  // Read the script back from the layers, last move first.
  const ops = [];
  let k = foundK;
  x = layers[foundD][foundK + foundD + 2] - 1;
  for (let d = foundD; d >= 1; d--) {
    const prev = layers[d - 1];
    const j = k + d;
    const sDel = prev[j];
    const sIns = prev[j + 2];
    const canDel = sDel !== 0 && sDel - 1 < n;
    const canIns = sIns !== 0 && sIns - k - 2 < m;
    let xAfter;
    let kind;
    if (canDel && (!canIns || sDel >= sIns - 1)) {
      xAfter = sDel;
      kind = DEL;
    } else {
      xAfter = sIns - 1;
      kind = INS;
    }
    const snake = x - xAfter;
    if (snake > 0) ops.push({ kind: KEEP, count: snake });
    ops.push({ kind, count: 1 });
    x = kind === DEL ? sDel - 1 : sIns - 1;
    k = kind === DEL ? k - 1 : k + 1;
  }
  if (x > 0) ops.push({ kind: KEEP, count: x });
  ops.reverse();

  // Merge neighbours of one kind (the snakes and the single moves interleave).
  const runs = [];
  for (const op of ops) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === op.kind) last.count += op.count;
    else runs.push({ kind: op.kind, count: op.count });
  }
  return runs;
}

/** A patch line: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, split, i) {
  const text = lineText(split, i);
  return text.endsWith('\n') ? op + text : op + text + '\n%\n';
}

/** makefun-diff 1.0.0's patch of input.old into input.new. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('diff-speed: the input is { old, new }, two strings');
  }
  const intern = new Map();
  const oldSplit = splitLines(input.old, intern);
  const newSplit = splitLines(input.new, intern);
  const a = oldSplit.ids;
  const b = newSplit.ids;
  const n = a.length;
  const m = b.length;

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;

  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  const mid = editRuns(a.subarray(prefix, n - suffix), b.subarray(prefix, m - suffix));
  for (const r of mid) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === r.kind) last.count += r.count;
    else runs.push({ kind: r.kind, count: r.count });
  }
  if (suffix > 0) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === KEEP) last.count += suffix;
    else runs.push({ kind: KEEP, count: suffix });
  }

  // The change runs: each a stretch of deletions and insertions between two
  // kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DEL) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', oldSplit, at));
      for (let i = 0; i < c.dels; i++) out.push(written('-', oldSplit, c.o + i));
      for (let i = 0; i < c.ins; i++) out.push(written('+', newSplit, c.p + i));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', oldSplit, at));
  }
  return out.join('');
}
