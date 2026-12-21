/* omr.js — nhận dạng phiếu TLTN (Sở GDĐT Phú Thọ) từ ảnh chụp.
 * Không phụ thuộc thư viện ngoài. Các bước:
 *  1. Tìm các ô vuông đen định vị (10 ô) trên ảnh.
 *  2. Ghép với mẫu -> ma trận homography (mẫu -> ảnh).
 *  3. Đo độ đậm của từng ô tròn (602 ô) -> mảng f (0..1).
 *  4. decode(): chuyển f thành SBD, mã đề, đáp án 3 phần.
 */
(function (global) {
  'use strict';
  const T = global.TEMPLATE;

  /* ---------- Danh sách ô tròn ---------- */
  const BUB = []; // {x,y,t,...}
  const IDX = { sbd: [], made: [], p1: [], p2: [], p3: [] };
  function add(x, y, meta) { BUB.push(Object.assign({ x, y }, meta)); return BUB.length - 1; }
  for (let c = 0; c < 8; c++) { IDX.sbd[c] = []; for (let d = 0; d < 10; d++) IDX.sbd[c][d] = add(T.sbd[c][d][0], T.sbd[c][d][1], { t: 'sbd', c, d }); }
  for (let c = 0; c < 4; c++) { IDX.made[c] = []; for (let d = 0; d < 10; d++) IDX.made[c][d] = add(T.made[c][d][0], T.made[c][d][1], { t: 'made', c, d }); }
  for (let q = 0; q < 40; q++) { IDX.p1[q] = []; for (let o = 0; o < 4; o++) IDX.p1[q][o] = add(T.p1[q][o][0], T.p1[q][o][1], { t: 'p1', q, o }); }
  for (let q = 0; q < 8; q++) { IDX.p2[q] = []; for (let i = 0; i < 4; i++) { IDX.p2[q][i] = []; for (let s = 0; s < 2; s++) IDX.p2[q][i][s] = add(T.p2[q][i][s][0], T.p2[q][i][s][1], { t: 'p2', q, i, s }); } }
  for (let q = 0; q < 6; q++) {
    const b = T.p3[q];
    const o = { minus: add(b.minus[0][0], b.minus[0][1], { t: 'p3', q, c: 0, sym: '-' }), comma: [], digits: [] };
    for (let k = 0; k < 2; k++) o.comma[k] = add(b.comma[k][0], b.comma[k][1], { t: 'p3', q, c: k + 1, sym: ',' });
    for (let c = 0; c < 4; c++) { o.digits[c] = []; for (let d = 0; d < 10; d++) o.digits[c][d] = add(b.digits[c][d][0], b.digits[c][d][1], { t: 'p3', q, c, sym: String(d) }); }
    IDX.p3[q] = o;
  }
  const NB = BUB.length; // 602

  /* ---------- Hình học ---------- */
  function applyH(H, x, y) {
    const d = H[6] * x + H[7] * y + H[8];
    return [(H[0] * x + H[1] * y + H[2]) / d, (H[3] * x + H[4] * y + H[5]) / d];
  }
  function mul3(A, B) {
    const C = new Array(9);
    for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) C[i * 3 + j] = A[i * 3] * B[j] + A[i * 3 + 1] * B[3 + j] + A[i * 3 + 2] * B[6 + j];
    return C;
  }
  function norm(pts) {
    let cx = 0, cy = 0; const n = pts.length;
    for (const p of pts) { cx += p[0]; cy += p[1]; }
    cx /= n; cy /= n;
    let md = 0; for (const p of pts) md += Math.hypot(p[0] - cx, p[1] - cy);
    md /= n; const s = md > 1e-9 ? Math.SQRT2 / md : 1;
    return { pts: pts.map(p => [(p[0] - cx) * s, (p[1] - cy) * s]), T: [s, 0, -s * cx, 0, s, -s * cy, 0, 0, 1], Ti: [1 / s, 0, cx, 0, 1 / s, cy, 0, 0, 1] };
  }
  function solve8(A, b) {
    const n = 8;
    for (let i = 0; i < n; i++) {
      let m = i;
      for (let r = i + 1; r < n; r++) if (Math.abs(A[r][i]) > Math.abs(A[m][i])) m = r;
      if (Math.abs(A[m][i]) < 1e-12) return null;
      [A[i], A[m]] = [A[m], A[i]]; [b[i], b[m]] = [b[m], b[i]];
      for (let r = i + 1; r < n; r++) {
        const f = A[r][i] / A[i][i];
        for (let c = i; c < n; c++) A[r][c] -= f * A[i][c];
        b[r] -= f * b[i];
      }
    }
    const x = new Array(n);
    for (let i = n - 1; i >= 0; i--) {
      let s = b[i];
      for (let c = i + 1; c < n; c++) s -= A[i][c] * x[c];
      x[i] = s / A[i][i];
    }
    return x;
  }
  /** Homography src->dst (>=4 điểm, bình phương tối thiểu). */
  function homography(src, dst) {
    if (src.length < 4) return null;
    const ns = norm(src), nd = norm(dst);
    const A = Array.from({ length: 8 }, () => new Array(8).fill(0)), b = new Array(8).fill(0);
    for (let i = 0; i < src.length; i++) {
      const [x, y] = ns.pts[i], [u, v] = nd.pts[i];
      const r1 = [x, y, 1, 0, 0, 0, -u * x, -u * y], r2 = [0, 0, 0, x, y, 1, -v * x, -v * y];
      for (let a = 0; a < 8; a++) {
        for (let c = 0; c < 8; c++) A[a][c] += r1[a] * r1[c] + r2[a] * r2[c];
        b[a] += r1[a] * u + r2[a] * v;
      }
    }
    const h = solve8(A, b);
    if (!h) return null;
    const Hn = [h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7], 1];
    const H = mul3(nd.Ti, mul3(Hn, ns.T));
    const k = H[8]; return H.map(v => v / k);
  }

  /* ---------- Xử lý ảnh ---------- */
  function toGray(img) {
    const d = img.data, n = img.width * img.height, g = new Uint8Array(n);
    for (let i = 0, j = 0; i < n; i++, j += 4) g[i] = (d[j] * 77 + d[j + 1] * 150 + d[j + 2] * 29) >> 8;
    return g;
  }

  /** Tìm các khối đen vuông (ứng viên ô định vị). */
  function findSquares(gray, w, h) {
    const L = Math.max(w, h);
    const win = Math.max(15, Math.round(L / 16)) | 1, half = win >> 1;
    // ảnh tích phân
    const W1 = w + 1, I = new Int32Array(W1 * (h + 1));
    for (let y = 0; y < h; y++) {
      let row = 0;
      for (let x = 0; x < w; x++) { row += gray[y * w + x]; I[(y + 1) * W1 + x + 1] = I[y * W1 + x + 1] + row; }
    }
    const bin = new Uint8Array(w * h);
    for (let y = 0; y < h; y++) {
      const y0 = Math.max(0, y - half), y1 = Math.min(h - 1, y + half);
      for (let x = 0; x < w; x++) {
        const x0 = Math.max(0, x - half), x1 = Math.min(w - 1, x + half);
        const area = (x1 - x0 + 1) * (y1 - y0 + 1);
        const s = I[(y1 + 1) * W1 + x1 + 1] - I[y0 * W1 + x1 + 1] - I[(y1 + 1) * W1 + x0] + I[y0 * W1 + x0];
        bin[y * w + x] = gray[y * w + x] * area < s * 0.62 ? 1 : 0;
      }
    }
    const minS = Math.max(4, L * 0.0045), maxS = L * 0.07;
    const stack = new Int32Array(w * h);
    const out = [];
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) {
        const p0 = y * w + x;
        if (bin[p0] !== 1) continue;
        let sp = 0; stack[sp++] = p0; bin[p0] = 2;
        let minx = x, maxx = x, miny = y, maxy = y, area = 0, sx = 0, sy = 0;
        while (sp) {
          const p = stack[--sp], py = (p / w) | 0, px = p - py * w;
          area++; sx += px; sy += py;
          if (px < minx) minx = px; if (px > maxx) maxx = px; if (py < miny) miny = py; if (py > maxy) maxy = py;
          if (px > 0 && bin[p - 1] === 1) { bin[p - 1] = 2; stack[sp++] = p - 1; }
          if (px < w - 1 && bin[p + 1] === 1) { bin[p + 1] = 2; stack[sp++] = p + 1; }
          if (py > 0 && bin[p - w] === 1) { bin[p - w] = 2; stack[sp++] = p - w; }
          if (py < h - 1 && bin[p + w] === 1) { bin[p + w] = 2; stack[sp++] = p + w; }
        }
        const bw = maxx - minx + 1, bh = maxy - miny + 1;
        if (bw < minS || bh < minS || bw > maxS || bh > maxS) continue;
        const ar = bw / bh; if (ar < 0.6 || ar > 1.67) continue;
        const fill = area / (bw * bh); if (fill < 0.78) continue;
        if (minx <= 1 || miny <= 1 || maxx >= w - 2 || maxy >= h - 2) continue; // bị cắt mép ảnh
        out.push({ x: sx / area, y: sy / area, s: Math.sqrt(area), area });
      }
    }
    out.sort((a, b) => b.area - a.area);
    return out.slice(0, 45);
  }

  const MK = T.markers; // 10 điểm tâm ô định vị (pt)
  const TRIPLES = [[0, 1, 8], [0, 1, 9], [0, 7, 8], [1, 8, 9], [0, 6, 7], [1, 6, 8]];

  function affine3(p, q) { // p (3 điểm mẫu) -> q (3 điểm ảnh)
    const [a, b, c] = p;
    const det = (b[0] - a[0]) * (c[1] - a[1]) - (c[0] - a[0]) * (b[1] - a[1]);
    if (Math.abs(det) < 1e-6) return null;
    const solve = (v0, v1, v2) => {
      const A1 = ((v1 - v0) * (c[1] - a[1]) - (v2 - v0) * (b[1] - a[1])) / det;
      const B1 = ((v2 - v0) * (b[0] - a[0]) - (v1 - v0) * (c[0] - a[0])) / det;
      return [A1, B1, v0 - A1 * a[0] - B1 * a[1]];
    };
    const X = solve(q[0][0], q[1][0], q[2][0]), Y = solve(q[0][1], q[1][1], q[2][1]);
    return [X[0], X[1], X[2], Y[0], Y[1], Y[2], 0, 0, 1];
  }
  function matchMarkers(H, cands, tolPx) {
    const used = new Set(), pairs = [];
    let err = 0;
    for (let i = 0; i < MK.length; i++) {
      const [px, py] = applyH(H, MK[i][0], MK[i][1]);
      let best = -1, bd = tolPx;
      for (let j = 0; j < cands.length; j++) {
        if (used.has(j)) continue;
        const d = Math.hypot(cands[j].x - px, cands[j].y - py);
        if (d < bd) { bd = d; best = j; }
      }
      if (best >= 0) { used.add(best); pairs.push([i, best]); err += bd * bd; }
    }
    return { pairs, err };
  }
  /** Tìm homography mẫu->ảnh từ các ứng viên. */
  function fitPage(cands) {
    const n = cands.length;
    if (n < 4) return null;
    let hyps = [];
    for (const tr of TRIPLES) {
      const P = tr.map(i => MK[i]);
      const dP1 = Math.hypot(P[1][0] - P[0][0], P[1][1] - P[0][1]), dP2 = Math.hypot(P[2][0] - P[0][0], P[2][1] - P[0][1]);
      for (let a = 0; a < n; a++) for (let b = 0; b < n; b++) {
        if (b === a) continue;
        const s1 = Math.hypot(cands[b].x - cands[a].x, cands[b].y - cands[a].y) / dP1;
        for (let c = 0; c < n; c++) {
          if (c === a || c === b) continue;
          const s2 = Math.hypot(cands[c].x - cands[a].x, cands[c].y - cands[a].y) / dP2;
          if (s1 < 0.3 || s2 < 0.3 || s1 / s2 > 1.45 || s2 / s1 > 1.45) continue;
          const A = affine3(P, [[cands[a].x, cands[a].y], [cands[b].x, cands[b].y], [cands[c].x, cands[c].y]]);
          if (!A) continue;
          if (A[0] * A[4] - A[1] * A[3] <= 0) continue; // không cho lật gương
          const sc = (s1 + s2) / 2;
          const m = matchMarkers(A, cands, 16 * sc);
          if (m.pairs.length >= 4) hyps.push({ A, cnt: m.pairs.length, err: m.err, sc, pairs: m.pairs });
        }
      }
    }
    if (!hyps.length) return null;
    hyps.sort((x, y) => y.cnt - x.cnt || x.err - y.err);
    hyps = hyps.slice(0, 12);
    let best = null;
    for (const hy of hyps) {
      let pairs = hy.pairs, H = null;
      for (let it = 0; it < 4; it++) {
        if (pairs.length < 4) { H = null; break; }
        H = homography(pairs.map(p => MK[p[0]]), pairs.map(p => [cands[p[1]].x, cands[p[1]].y]));
        if (!H) break;
        pairs = matchMarkers(H, cands, hy.sc * (it < 2 ? 8 : 5)).pairs;
      }
      if (!H || pairs.length < 4) continue;
      H = homography(pairs.map(p => MK[p[0]]), pairs.map(p => [cands[p[1]].x, cands[p[1]].y]));
      if (!H) continue;
      let e = 0;
      for (const p of pairs) { const [px, py] = applyH(H, MK[p[0]][0], MK[p[0]][1]); e += Math.hypot(px - cands[p[1]].x, py - cands[p[1]].y); }
      const rms = e / pairs.length / hy.sc; // pt
      if (!best || pairs.length > best.count || (pairs.length === best.count && rms < best.rms)) best = { H, count: pairs.length, rms, scale: hy.sc, pairs };
    }
    return best;
  }

  /* ---------- Đo độ đậm ô tròn ---------- */
  const DISC = [[0, 0]];
  for (let k = 0; k < 6; k++) DISC.push([0.28 * Math.cos(k * Math.PI / 3), 0.28 * Math.sin(k * Math.PI / 3)]);
  for (let k = 0; k < 12; k++) DISC.push([0.56 * Math.cos(k * Math.PI / 6 + 0.26), 0.56 * Math.sin(k * Math.PI / 6 + 0.26)]);
  const RING = [];
  for (let k = 0; k < 16; k++) RING.push([Math.cos(k * Math.PI / 8), Math.sin(k * Math.PI / 8)]);

  function bil(g, w, h, x, y) {
    if (x < 0 || y < 0 || x >= w - 1 || y >= h - 1) return 255;
    const x0 = x | 0, y0 = y | 0, fx = x - x0, fy = y - y0, i = y0 * w + x0;
    return (g[i] * (1 - fx) + g[i + 1] * fx) * (1 - fy) + (g[i + w] * (1 - fx) + g[i + w + 1] * fx) * fy;
  }
  function median(a) { const b = Array.from(a).sort((x, y) => x - y); return b[b.length >> 1]; }

  function measure(gray, w, h, H) {
    const r = T.r, M = new Float32Array(NB), R = new Float32Array(NB);
    for (let i = 0; i < NB; i++) {
      const bx = BUB[i].x, by = BUB[i].y;
      let s = 0;
      for (const o of DISC) { const p = applyH(H, bx + o[0] * r, by + o[1] * r); s += bil(gray, w, h, p[0], p[1]); }
      M[i] = s / DISC.length;
      let s2 = 0;
      for (const o of RING) { const p = applyH(H, bx + o[0] * r, by + o[1] * r); s2 += bil(gray, w, h, p[0], p[1]); }
      R[i] = s2 / RING.length;
    }
    const gp = median(M);
    // giấy cục bộ (chống bóng đổ)
    const f = new Float32Array(NB), paper = new Float32Array(NB);
    for (let i = 0; i < NB; i++) {
      let sum = 0, cnt = 0;
      for (let j = 0; j < NB; j++) {
        if (M[j] < gp * 0.85) continue;
        const dx = BUB[j].x - BUB[i].x, dy = BUB[j].y - BUB[i].y;
        if (dx * dx + dy * dy < 3600) { sum += M[j]; cnt++; }
      }
      paper[i] = cnt >= 4 ? sum / cnt : gp;
      f[i] = Math.max(0, Math.min(1, 1 - M[i] / paper[i]));
    }
    const ringDark = []; for (let i = 0; i < NB; i++) ringDark.push(1 - R[i] / paper[i]);
    return { f, align: median(ringDark), paper: gp };
  }

  /* ---------- API chính ---------- */
  /** Phân tích ảnh: img là ImageData. */
  function analyze(img) {
    const w = img.width, h = img.height;
    const gray = toGray(img);
    const cands = findSquares(gray, w, h);
    const fit = fitPage(cands);
    if (!fit || fit.count < 5) return { ok: false, found: cands.length, count: fit ? fit.count : 0 };
    const m = measure(gray, w, h, fit.H);
    return { ok: true, H: fit.H, count: fit.count, rms: fit.rms, f: m.f, align: m.align, paper: m.paper, w, h };
  }
  /** Nhận dạng nhanh cho camera trực tiếp (chỉ tìm ô định vị). */
  function quick(img) {
    const w = img.width, h = img.height;
    const gray = toGray(img);
    const cands = findSquares(gray, w, h);
    const fit = fitPage(cands);
    if (!fit) return { count: 0, found: cands.length };
    const q = [[0, 0], [T.page[0], 0], [T.page[0], T.page[1]], [0, T.page[1]]].map(p => applyH(fit.H, p[0], p[1]));
    return { count: fit.count, quad: q, rms: fit.rms, found: cands.length };
  }

  /** Nắn phiếu về dạng chuẩn (canvas), scale = px/pt. */
  function warp(img, H, scale) {
    const W = Math.round(T.page[0] * scale), Hh = Math.round(T.page[1] * scale);
    const cv = document.createElement('canvas'); cv.width = W; cv.height = Hh;
    const ctx = cv.getContext('2d'), out = ctx.createImageData(W, Hh);
    const src = img.data, w = img.width, h = img.height, od = out.data;
    for (let v = 0; v < Hh; v++) {
      for (let u = 0; u < W; u++) {
        const X = u / scale, Y = v / scale;
        const d = H[6] * X + H[7] * Y + H[8];
        const x = (H[0] * X + H[1] * Y + H[2]) / d, y = (H[3] * X + H[4] * Y + H[5]) / d;
        const o = (v * W + u) * 4;
        if (x < 0 || y < 0 || x >= w - 1 || y >= h - 1) { od[o] = od[o + 1] = od[o + 2] = 128; od[o + 3] = 255; continue; }
        const x0 = x | 0, y0 = y | 0, fx = x - x0, fy = y - y0, i = (y0 * w + x0) * 4;
        const a = (1 - fx) * (1 - fy), b = fx * (1 - fy), c = (1 - fx) * fy, e = fx * fy, j = i + w * 4;
        od[o] = src[i] * a + src[i + 4] * b + src[j] * c + src[j + 4] * e;
        od[o + 1] = src[i + 1] * a + src[i + 5] * b + src[j + 1] * c + src[j + 5] * e;
        od[o + 2] = src[i + 2] * a + src[i + 6] * b + src[j + 2] * c + src[j + 6] * e;
        od[o + 3] = 255;
      }
    }
    ctx.putImageData(out, 0, 0);
    return cv;
  }

  /* ---------- Giải mã ---------- */
  /** Chọn các ô tô trong một nhóm. vals: mảng f. */
  function pick(vals, thr, rel) {
    let fmax = 0, imax = -1;
    vals.forEach((v, i) => { if (v > fmax) { fmax = v; imax = i; } });
    const sel = [];
    if (fmax >= thr) vals.forEach((v, i) => { if (v >= Math.max(thr, rel * fmax)) sel.push(i); });
    let unc = false;
    if (fmax >= thr * 0.55 && fmax < thr * 1.45) unc = true;           // tô mờ
    vals.forEach((v, i) => { if (!sel.includes(i) && v >= thr * 0.75) unc = true; }); // có vết/ tẩy chưa sạch
    return { sel, unc, fmax, imax };
  }

  const L4 = ['A', 'B', 'C', 'D'];
  /** f: mảng độ đậm (0..1) độ dài NB. */
  function decode(f, thr, rel) {
    thr = thr || 0.22; rel = rel || 0.55;
    const g = (i) => f[i];
    const res = { sbd: '', made: '', unc: { sbd: false, made: false, p1: [], p2: [], p3: [] }, p1: [], p2: [], p3: [], p3cols: [] };
    const digitCol = (arr) => {
      const p = pick(arr.map(g), thr, rel);
      if (p.sel.length === 0) return { ch: '_', unc: p.unc };
      if (p.sel.length > 1) return { ch: '*', unc: true };
      return { ch: String(p.sel[0]), unc: p.unc };
    };
    for (let c = 0; c < 8; c++) { const d = digitCol(IDX.sbd[c]); res.sbd += d.ch; if (d.unc) res.unc.sbd = true; }
    for (let c = 0; c < 4; c++) { const d = digitCol(IDX.made[c]); res.made += d.ch; if (d.unc) res.unc.made = true; }
    for (let q = 0; q < 40; q++) {
      const p = pick(IDX.p1[q].map(g), thr, rel);
      res.p1[q] = p.sel.map(i => L4[i]).join('');
      res.unc.p1[q] = p.unc || p.sel.length > 1;
    }
    for (let q = 0; q < 8; q++) {
      res.p2[q] = []; res.unc.p2[q] = [];
      for (let i = 0; i < 4; i++) {
        const p = pick(IDX.p2[q][i].map(g), thr, rel);
        res.p2[q][i] = p.sel.map(s => (s === 0 ? 'D' : 'S')).join('');
        res.unc.p2[q][i] = p.unc || p.sel.length > 1;
      }
    }
    for (let q = 0; q < 6; q++) {
      const o = IDX.p3[q];
      let text = '', ended = false, unc = false, cols = [];
      for (let c = 0; c < 4; c++) {
        const syms = [], ids = [];
        if (c === 0) { syms.push('-'); ids.push(o.minus); }
        if (c === 1 || c === 2) { syms.push(','); ids.push(o.comma[c - 1]); }
        for (let d = 0; d < 10; d++) { syms.push(String(d)); ids.push(o.digits[c][d]); }
        const p = pick(ids.map(g), thr, rel);
        let ch = '';
        if (p.sel.length >= 1) ch = syms[p.imax];
        if (p.sel.length > 1) unc = true;
        if (p.unc) unc = true;
        cols.push(ch);
        if (ended) { if (ch) unc = true; continue; }
        if (!ch) ended = true; else text += ch;
      }
      res.p3[q] = text; res.unc.p3[q] = unc; res.p3cols[q] = cols;
    }
    return res;
  }

  global.OMR = { BUB, IDX, NB, analyze, quick, warp, decode, homography, applyH, findSquares, fitPage, toGray };
})(window);
