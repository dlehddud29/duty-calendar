/* 근무표 사진을 인터넷 없이 이 기기에서 읽는다.
   1) 사용자가 누른 네 귀퉁이 칸으로 날짜 칸 영역을 대강 잡고
   2) 표의 선을 찾아 칸 위치를 정확히 맞춘 뒤
   3) 칸을 하나씩 잘라 글자 모양을 견본과 비교한다. */
(function (root) {
  'use strict';
  var C = 48, M = 7, S = C - 2 * M, F = 14;

  function solve(A, b) {
    var n = b.length, i, j, k;
    for (i = 0; i < n; i++) {
      var p = i;
      for (j = i + 1; j < n; j++) if (Math.abs(A[j][i]) > Math.abs(A[p][i])) p = j;
      var t = A[i]; A[i] = A[p]; A[p] = t; var tb = b[i]; b[i] = b[p]; b[p] = tb;
      for (j = i + 1; j < n; j++) {
        var f = A[j][i] / A[i][i];
        for (k = i; k < n; k++) A[j][k] -= f * A[i][k];
        b[j] -= f * b[i];
      }
    }
    var x = new Array(n);
    for (i = n - 1; i >= 0; i--) { var s = b[i]; for (j = i + 1; j < n; j++) s -= A[i][j] * x[j]; x[i] = s / A[i][i]; }
    return x;
  }
  /* 네 쌍의 (u,v) → (x,y) 대응으로 원근 변환을 구한다 */
  function fitH(uv, xy) {
    var A = [], b = [];
    for (var i = 0; i < 4; i++) {
      var u = uv[i][0], v = uv[i][1], x = xy[i].x, y = xy[i].y;
      A.push([u, v, 1, 0, 0, 0, -x * u, -x * v]); b.push(x);
      A.push([0, 0, 0, u, v, 1, -y * u, -y * v]); b.push(y);
    }
    return solve(A, b);
  }
  var UNIT = [[0, 0], [1, 0], [1, 1], [0, 1]];
  /* 펴진 좌표 (u,v: 0..1) → 사진 좌표. corners = [좌상, 우상, 우하, 좌하] */
  function homography(c) { return fitH(UNIT, c); }
  function map(h, u, v) { var w = h[6] * u + h[7] * v + 1; return [(h[0] * u + h[1] * v + h[2]) / w, (h[3] * u + h[4] * v + h[5]) / w]; }
  function px(img, x, y) {
    var W = img.w, H = img.h;
    if (x < 0) x = 0; if (y < 0) y = 0; if (x > W - 1.001) x = W - 1.001; if (y > H - 1.001) y = H - 1.001;
    var x0 = x | 0, y0 = y | 0, fx = x - x0, fy = y - y0, i = y0 * W + x0, g = img.g;
    return (g[i] * (1 - fx) + g[i + 1] * fx) * (1 - fy) + (g[i + W] * (1 - fx) + g[i + W + 1] * fx) * fy;
  }
  /* 네 귀퉁이 칸의 가운데를 누른 점 → 날짜 칸 영역의 네 모서리 */
  function cornersFromCenters(t, cols, rows) {
    var a = 0.5 / cols, b = 0.5 / rows, h = fitH([[a, b], [1 - a, b], [1 - a, 1 - b], [a, 1 - b]], t);
    return UNIT.map(function (d) { var p = map(h, d[0], d[1]); return { x: p[0], y: p[1] }; });
  }

  /* ---- 표의 선 찾기 ---- */
  function highpass(prof, P) {
    var L = prof.length, out = new Float32Array(L), acc = new Float64Array(L + 1), i;
    for (i = 0; i < L; i++) acc[i + 1] = acc[i] + prof[i];
    for (i = 0; i < L; i++) { var a = Math.max(0, i - P), b = Math.min(L, i + P + 1); out[i] = prof[i] - (acc[b] - acc[a]) / (b - a); }
    return out;
  }
  function at(a, x) { var x0 = Math.floor(x); if (x0 < 0 || x0 + 1 >= a.length) return -1e4; var f = x - x0; return a[x0] * (1 - f) + a[x0 + 1] * f; }
  /* 같은 간격으로 n+1개 늘어선 선이 프로필의 어디에 놓이는지: 가운데 위치 c 근처에서 밀림 d 와 간격 비율 s 를 찾는다 */
  function comb(hp, n, c, pitch, dMax, s0, sRange) {
    var best = -1e18, bd = 0, bs = s0, step = Math.max(0.0015, sRange / 6);
    for (var s = s0 - sRange; s <= s0 + sRange + 1e-9; s += step) for (var d = -dMax; d <= dMax + 1e-9; d += 0.5) {
      var sum = 0; for (var i = 0; i <= n; i++) sum += at(hp, c + d + (i - n / 2) * pitch * s);
      if (sum > best) { best = sum; bd = d; bs = s; }
    }
    return { d: bd, s: bs, score: best / (n + 1) };
  }
  function linfit(xs, ys) {
    var n = xs.length, sx = 0, sy = 0, sxx = 0, sxy = 0;
    for (var i = 0; i < n; i++) { sx += xs[i]; sy += ys[i]; sxx += xs[i] * xs[i]; sxy += xs[i] * ys[i]; }
    var den = n * sxx - sx * sx, b = den ? (n * sxy - sx * sy) / den : 0;
    return { a: (sy - b * sx) / n, b: b };
  }
  /* 대강 잡은 모서리(오차 반 칸 이내)를 표의 선에 맞춘다 */
  function refine(img, corners, cols, rows) {
    var P = 20, c = corners.map(function (p) { return { x: p.x, y: p.y }; });
    for (var it = 0; it < 3; it++) {
      var h = homography(c), Wd = (cols + 2) * P, Hd = (rows + 2) * P, D = new Float32Array(Wd * Hd), X, Y;
      for (Y = 0; Y < Hd; Y++) for (X = 0; X < Wd; X++) { var p = map(h, ((X + 0.5) / P - 1) / cols, ((Y + 0.5) / P - 1) / rows); D[Y * Wd + X] = 255 - px(img, p[0], p[1]); }
      var dMax = (it === 0 ? 0.5 : it === 1 ? 0.25 : 0.12) * P, first = it === 0;
      /* vertical=true: 세로선의 x 위치를, y 범위 [from,to) 를 더한 프로필에서 찾는다 */
      var profile = function (vertical, from, to) {
        var L = vertical ? Wd : Hd, pr = new Float32Array(L);
        for (var a = 0; a < L; a++) { var s2 = 0; for (var q = from; q < to; q++) s2 += vertical ? D[q * Wd + a] : D[a * Wd + q]; pr[a] = s2; }
        return highpass(pr, P);
      };
      var edges = function (vertical) {
        var n = vertical ? cols : rows, other = vertical ? rows : cols, L = vertical ? Wd : Hd, len = other * P;
        /* 누른 점이 칸 가운데에서 벗어난 만큼 간격이 달라 보인다. 칸 수가 적을수록 그 비율이 크다 */
        var g = comb(profile(vertical, P, P + len), n, L / 2, P, dMax, 1, first ? Math.max(0.03, 0.7 / n) : 0.012);
        var nb = Math.max(2, Math.min(4, Math.floor(other / 3))), pos = [], lo = [], hi = [];
        for (var k = 0; k < nb; k++) {
          var f0 = Math.round(P + len * k / nb), f1 = Math.round(P + len * (k + 1) / nb);
          var hp = profile(vertical, f0, f1), base = L / 2 + g.d, r = comb(hp, n, base, P * g.s, 0.2 * P, 1, 0.006);
          pos.push((f0 + f1) / 2); lo.push(base + r.d - n / 2 * P * g.s * r.s); hi.push(base + r.d + n / 2 * P * g.s * r.s);
        }
        return [linfit(pos, lo), linfit(pos, hi)];
      };
      var ve = edges(true), he = edges(false);
      var meet = function (v, hl) { var x = v.a, y = 0; for (var k = 0; k < 8; k++) { y = hl.a + hl.b * x; x = v.a + v.b * y; } return [x, y]; };
      var pts = [meet(ve[0], he[0]), meet(ve[1], he[0]), meet(ve[1], he[1]), meet(ve[0], he[1])];
      c = pts.map(function (q) { var m = map(h, (q[0] / P - 1) / cols, (q[1] / P - 1) / rows); return { x: m[0], y: m[1] }; });
    }
    return { corners: c };
  }
  /* 긴 방향(a)으로 3차, 짧은 방향(b)으로 2차인 매끈한 곡면. a, b 는 -1..1 */
  function basis(a, b) { return [1, a, b, a * b, a * a, b * b, a * a * b, a * b * b, a * a * a]; }
  function polyfit(ms) { // ms: [{a,b,v,w}] → 계수. 튀는 값은 버려 가며 몇 번 다시 맞춘다
    var K = 9, co = new Array(K).fill(0), it, i, j, k;
    for (it = 0; it < 5; it++) {
      var res = ms.map(function (m) { var B = basis(m.a, m.b), p = 0; for (k = 0; k < K; k++) p += co[k] * B[k]; return Math.abs(m.v - p); });
      var sorted = res.slice().sort(function (x, y) { return x - y; }), cut = it === 0 ? 1e9 : Math.max(1.2, 3 * sorted[(sorted.length * 0.5) | 0]);
      var A = [], bb = new Array(K).fill(0);
      for (i = 0; i < K; i++) { A.push(new Array(K).fill(0)); A[i][i] = i === 0 ? 1e-9 : 0.02; }
      ms.forEach(function (m, q) { if (res[q] > cut) return; var B = basis(m.a, m.b); for (i = 0; i < K; i++) { bb[i] += m.w * B[i] * m.v; for (j = 0; j < K; j++) A[i][j] += m.w * B[i] * B[j]; } });
      co = solve(A, bb);
    }
    return co;
  }
  function polyval(co, a, b) { var B = basis(a, b), p = 0; for (var k = 0; k < B.length; k++) p += co[k] * B[k]; return p; }
  /* 대강 맞춘 뒤, 선을 하나하나 찾아 종이가 휘거나 비스듬해 생기는 어긋남까지 따라간다 */
  function fitGrid(img, corners, cols, rows, skipRough) {
    var c = skipRough ? corners : refine(img, corners, cols, rows).corners, P = 24, h = homography(c), Wd = (cols + 2) * P, Hd = (rows + 2) * P, D = new Float32Array(Wd * Hd), X, Y;
    for (Y = 0; Y < Hd; Y++) for (X = 0; X < Wd; X++) { var p = map(h, ((X + 0.5) / P - 1) / cols, ((Y + 0.5) / P - 1) / rows); D[Y * Wd + X] = 255 - px(img, p[0], p[1]); }
    /* prev: 앞서 맞춘 곡면이 있으면 그 자리 근처만 좁게 다시 찾는다 */
    var lines = function (vertical, prev) {
      var n = vertical ? cols : rows, other = vertical ? rows : cols, L = vertical ? Wd : Hd, len = other * P;
      var nb = Math.max(2, Math.min(12, Math.round(other / (vertical ? 2 : 3)))), ms = [], k, i;
      for (k = 0; k < nb; k++) {
        var f0 = Math.round(P + len * k / nb), f1 = Math.round(P + len * (k + 1) / nb), pr = new Float32Array(L);
        for (var a = 0; a < L; a++) { var s2 = 0; for (var q = f0; q < f1; q++) s2 += vertical ? D[q * Wd + a] : D[a * Wd + q]; pr[a] = s2 / (f1 - f0); }
        var hp = highpass(pr, Math.round(P / 2)), sm = new Float32Array(L);
        for (i = 1; i < L - 1; i++) sm[i] = (hp[i - 1] + 2 * hp[i] + hp[i + 1]) / 4;
        for (i = 0; i <= n; i++) {
          var ca = 2 * i / n - 1, cb = 2 * ((f0 + f1) / 2 - P) / len - 1, base = P * (1 + i), pred = base + (prev ? polyval(prev, ca, cb) : 0), win = (prev ? 0.14 : 0.3) * P;
          var lo = Math.max(1, Math.round(pred - win)), hi = Math.min(L - 2, Math.round(pred + win)), bx = lo, x;
          for (x = lo; x <= hi; x++) if (sm[x] > sm[bx]) bx = x;
          if (sm[bx] < 4 || bx === lo || bx === hi) continue;
          var den = sm[bx - 1] - 2 * sm[bx] + sm[bx + 1], sub = den < 0 ? 0.5 * (sm[bx - 1] - sm[bx + 1]) / den : 0;
          ms.push({ a: ca, b: cb, v: bx + 0.5 + sub - base, w: Math.min(40, sm[bx]) });
        }
      }
      if (prev) { found += ms.length; want += nb * (n + 1); }
      return ms.length >= 12 ? polyfit(ms) : (prev || new Array(9).fill(0));
    };
    var found = 0, want = 0;
    var g = { h: h, P: P, cols: cols, rows: rows, cv: lines(true, lines(true)), ch: lines(false, lines(false)), corners: c };
    g.quality = want ? found / want : 0; // 있어야 할 자리에서 실제로 찾은 선의 비율
    return g;
  }
  function vx(g, i, Y) { return g.P * (1 + i) + polyval(g.cv, 2 * i / g.cols - 1, 2 * (Y / g.P - 1) / g.rows - 1); }
  function hy(g, j, X) { return g.P * (1 + j) + polyval(g.ch, 2 * j / g.rows - 1, 2 * (X / g.P - 1) / g.cols - 1); }
  /* 세로선 i 와 가로선 j 가 만나는 점의 사진 좌표 (i, j 는 소수여도 된다) */
  function point(g, i, j) {
    var X = g.P * (1 + i), Y = g.P * (1 + j); for (var k = 0; k < 3; k++) { Y = hy(g, j, X); X = vx(g, i, Y); }
    var m = map(g.h, (X / g.P - 1) / g.cols, (Y / g.P - 1) / g.rows); return { x: m[0], y: m[1] };
  }
  /* 첫 사람과 마지막 사람 칸을 누른 점 사이의 거리를 줄 간격으로 나눠 사람 수를 구한다.
     줄 간격은 가로선이 되풀이되는 주기에서 찾는다 */
  function countRows(img, taps) {
    var h = fitH(UNIT, taps), N = 1200, pad = 0.06, pr = new Float32Array(N), i, L;
    for (i = 0; i < N; i++) {
      var v = -pad + (1 + 2 * pad) * (i + 0.5) / N, s = 0;
      for (var u = 0; u <= 1.0001; u += 0.004) { var p = map(h, u, v); s += 255 - px(img, p[0], p[1]); }
      pr[i] = s;
    }
    var hp = highpass(pr, 12), span = N / (1 + 2 * pad), lo = Math.floor(span / 60), hi = Math.floor(span * 0.55), ac = new Float32Array(hi + 3), m = 0;
    for (i = 0; i < N; i++) if (hp[i] < 0) hp[i] = 0;
    for (L = lo - 2; L <= hi + 2; L++) { var a = 0; for (i = 0; i + L < N; i++) a += hp[i] * hp[i + L]; ac[L] = a / (N - L); }
    for (L = lo; L <= hi; L++) if (ac[L] > m) m = ac[L];
    var peak = function (c, w) { var b = Math.max(lo, Math.round(c - w)), e = Math.min(hi, Math.round(c + w)), bx = b; for (var q = b; q <= e; q++) if (ac[q] > ac[bx]) bx = q;
      var den = ac[bx - 1] - 2 * ac[bx] + ac[bx + 1]; return bx + (den < 0 ? 0.5 * (ac[bx - 1] - ac[bx + 1]) / den : 0); };
    var pitch = 0;
    for (L = lo; L <= hi; L++) if (ac[L] >= 0.55 * m && ac[L] >= ac[L - 1] && ac[L] >= ac[L + 1] && ac[L] >= ac[L - 2] && ac[L] >= ac[L + 2]) { pitch = peak(L, 1); break; }
    if (!pitch) return 0;
    for (var k = 2; k * pitch <= hi; k++) pitch = peak(k * pitch, Math.max(2, pitch * 0.15)) / k; // 여러 줄에 걸쳐 재서 더 정확하게
    return Math.max(1, Math.round(span / pitch)) + 1;
  }

  /* ---- 칸 읽기 ---- */
  /* 칸 (r,c) 의 네 변 위치(펴진 좌표) */
  function rect(g, r, c) {
    var Xc = g.P * (1.5 + c), Yc = g.P * (1.5 + r);
    return [vx(g, c, Yc), vx(g, c + 1, Yc), hy(g, r, Xc), hy(g, r + 1, Xc)];
  }
  /* 칸을 n×n 으로 잘라 온다. from..to 는 칸 안에서 쓸 범위(0..1) */
  function sample(img, g, r, c, n, from, to, out, off, stride) {
    var q = rect(g, r, c), P = g.P;
    for (var y = 0; y < n; y++) for (var x = 0; x < n; x++) {
      var X = q[0] + (q[1] - q[0]) * (from + (to - from) * (x + 0.5) / n), Y = q[2] + (q[3] - q[2]) * (from + (to - from) * (y + 0.5) / n);
      var p = map(g.h, (X / P - 1) / g.cols, (Y / P - 1) / g.rows);
      out[off + y * stride + x] = px(img, p[0], p[1]);
    }
  }
  function cell(img, g, r, c) { var out = new Float32Array(S * S); sample(img, g, r, c, S, M / C, 1 - M / C, out, 0, S); return out; }
  function blur(a) { // 3x3 평균 두 번: 주말 칸의 점무늬를 뭉갠다
    var b = new Float32Array(a.length);
    for (var pass = 0; pass < 2; pass++) {
      for (var y = 0; y < S; y++) for (var x = 0; x < S; x++) {
        var s = 0, n = 0;
        for (var dy = -1; dy <= 1; dy++) for (var dx = -1; dx <= 1; dx++) {
          var yy = y + dy, xx = x + dx; if (yy < 0 || yy >= S || xx < 0 || xx >= S) continue; s += a[yy * S + xx]; n++;
        }
        b[y * S + x] = s / n;
      }
      var t = a; a = b; b = t;
    }
    return a;
  }
  /* 칸 → 글자 모양 특징. minInk 보다 흐리면 빈칸(null). info.max 에 글자의 진하기를 남긴다 */
  function feature(cellPx, minInk, info) {
    var n = cellPx.length, sorted = Array.prototype.slice.call(cellPx).sort(function (a, b) { return a - b; });
    var bg = sorted[(n * 0.75) | 0], ink = new Float32Array(n), i, x, y;
    var gain = 150 / Math.max(25, bg); // 그림자 진 곳도 밝은 곳과 같은 진하기로 본다
    for (i = 0; i < n; i++) ink[i] = Math.max(0, bg - cellPx[i]) * gain;
    ink = blur(ink);
    var mx = 0, e0 = 4;
    for (i = 0; i < n; i++) { x = i % S; y = (i / S) | 0; if (x >= e0 && x < S - e0 && y >= e0 && y < S - e0 && ink[i] > mx) mx = ink[i]; }
    if (info) info.max = mx;
    var th = Math.max(minInk || 22, mx * 0.45), mask = new Uint8Array(n), cnt = 0, sx = 0, sy = 0, k;
    for (i = 0; i < n; i++) if (ink[i] > th) mask[i] = 1;
    /* 칸이 조금 어긋나게 잘려 가장자리에 표의 선이 걸렸으면(가장자리 줄의 대부분이 잉크) 그 줄을 지운다 */
    for (k = 0; k < 5; k++) [k, S - 1 - k].forEach(function (q) {
      var a = 0, b2 = 0, j; for (j = 0; j < S; j++) { a += mask[j * S + q]; b2 += mask[q * S + j]; }
      if (a >= S * 0.62) for (j = 0; j < S; j++) mask[j * S + q] = 0;
      if (b2 >= S * 0.62) for (j = 0; j < S; j++) mask[q * S + j] = 0;
    });
    for (i = 0; i < n; i++) if (mask[i]) { cnt++; sx += i % S; sy += (i / S) | 0; }
    if (info) info.count = cnt;
    if (cnt < 12) return null;
    var dx = Math.round(S / 2 - sx / cnt), dy = Math.round(S / 2 - sy / cnt), cen = new Float32Array(n);
    for (i = 0; i < n; i++) if (mask[i]) { x = (i % S) + dx; y = ((i / S) | 0) + dy; if (x >= 0 && x < S && y >= 0 && y < S) cen[y * S + x] = 1; }
    var f = new Float32Array(F * F), q = S / F, norm = 0;
    for (var fy = 0; fy < F; fy++) for (var fx = 0; fx < F; fx++) {
      var s = 0, m = 0;
      for (var y2 = Math.floor(fy * q); y2 < Math.ceil((fy + 1) * q); y2++) for (var x2 = Math.floor(fx * q); x2 < Math.ceil((fx + 1) * q); x2++) { s += cen[y2 * S + x2]; m++; }
      f[fy * F + fx] = s / m; norm += (s / m) * (s / m);
    }
    norm = Math.sqrt(norm) || 1; for (i = 0; i < f.length; i++) f[i] /= norm;
    return f;
  }
  function dot(a, b) { var s = 0; for (var i = 0; i < a.length; i++) s += a[i] * b[i]; return s; }
  /* 견본 중 가장 닮은 것. 닮은 정도가 낮거나 다른 글자와 비슷비슷하면 sure=false */
  function classify(f, protos) {
    var best = -1, code = '?', second = -1, i, s;
    for (i = 0; i < protos.length; i++) { s = dot(f, protos[i].f); if (s > best) { best = s; code = protos[i].code; } }
    for (i = 0; i < protos.length; i++) if (protos[i].code !== code) { s = dot(f, protos[i].f); if (s > second) second = s; }
    return { code: best < 0.6 ? '?' : code, sim: best, sure: best >= 0.8 && best - second >= 0.05 };
  }
  /* 표 전체를 읽는다. 결과 [행][열] = {code, sure, f}. f 는 글자 모양(빈칸은 null)으로, 사용자가 고친 값을 배우는 데 쓴다.
     한 사진 안에서 닮은 칸끼리 먼저 묶어 묶음의 평균 모양으로도 판정한다. 한 칸씩 볼 때보다 덜 틀리고, 둘이 어긋나면 표시한다 */
  function read(img, g, protos) {
    var cols = g.cols, rows = g.rows, cells = [], maxes = [], r, c, i, j, k;
    for (r = 0; r < rows; r++) for (c = 0; c < cols; c++) { var p = cell(img, g, r, c), inf = {}; feature(p, 1e9, inf); cells.push(p); maxes.push(inf.max); }
    /* 글자 진하기는 사진 밝기마다 다르므로, 이 사진의 보통 글자 진하기에 견주어 빈칸 문턱을 정한다 */
    var sorted = maxes.slice().sort(function (a, b) { return a - b; }), typical = sorted[(sorted.length * 0.6) | 0], minInk = Math.max(10, typical * 0.42);
    var feats = cells.map(function (p2) { return feature(p2, minInk); }), groups = [], member = [];
    for (i = 0; i < feats.length; i++) {
      var f = feats[i]; if (!f) continue;
      var best = -1, bi = -1;
      for (j = 0; j < groups.length; j++) { var s = dot(f, groups[j].f); if (s > best) { best = s; bi = j; } }
      if (best >= 0.86) {
        var g = groups[bi], nn = 0; g.n++;
        for (k = 0; k < f.length; k++) g.sum[k] += f[k];
        for (k = 0; k < f.length; k++) { g.f[k] = g.sum[k] / g.n; nn += g.f[k] * g.f[k]; }
        nn = Math.sqrt(nn); for (k = 0; k < f.length; k++) g.f[k] /= nn; member[i] = bi;
      } else { groups.push({ n: 1, sum: Float32Array.from(f), f: Float32Array.from(f) }); member[i] = groups.length - 1; }
    }
    groups.forEach(function (g2) { g2.res = classify(g2.f, protos); });
    var out = [];
    for (r = 0; r < rows; r++) {
      var row = [];
      for (c = 0; c < cols; c++) {
        i = r * cols + c;
        if (!feats[i]) { row.push({ code: '', sure: maxes[i] < minInk * 0.75, f: null }); continue; }
        var own = classify(feats[i], protos), grp = groups[member[i]], res;
        if (grp.n >= 3 && grp.res.code !== '?') res = { code: grp.res.code, sure: grp.res.sure && (own.code === grp.res.code || !own.sure) && own.sim >= 0.7 };
        else res = { code: own.code, sure: own.sure };
        if (own.code !== res.code && own.sure) res.sure = false;
        res.f = feats[i]; res.sim = own.sim; row.push(res);
      }
      out.push(row);
    }
    return out;
  }
  /* 표의 한 부분을 반듯하게 펴서 잘라 온다(칸 단위 좌표, 칸당 n픽셀). 날짜 칸 밖(이름 열, 날짜 머리글)도 된다.
     확인 화면에서 사진의 해당 줄을 그대로 보여 주는 데 쓴다 */
  function ext(co, a, b, da, db, e) {
    var v = polyval(co, a, b);
    if (da) v += da * (polyval(co, a, b) - polyval(co, a - (da > 0 ? e : -e), b)) / (da > 0 ? e : -e);
    if (db) v += db * (polyval(co, a, b) - polyval(co, a, b - (db > 0 ? e : -e))) / (db > 0 ? e : -e);
    return v;
  }
  function patch(img, g, r0, r1, i0, i1, n) {
    var W = Math.round((i1 - i0) * n), H = Math.round((r1 - r0) * n), out = new Uint8ClampedArray(W * H), P = g.P;
    for (var y = 0; y < H; y++) for (var x = 0; x < W; x++) {
      var i = i0 + (x + 0.5) / n, j = r0 + (y + 0.5) / n, ic = Math.min(g.cols, Math.max(0, i)), jc = Math.min(g.rows, Math.max(0, j));
      /* 날짜 칸 밖에서는 가장자리에서의 기울기를 그대로 이어 간다 */
      var a = 2 * ic / g.cols - 1, b = 2 * jc / g.rows - 1, da = 2 * (i - ic) / g.cols, db = 2 * (j - jc) / g.rows, e = 0.02;
      var X = P * (1 + i) + ext(g.cv, a, b, da, db, e), Y = P * (1 + j) + ext(g.ch, b, a, db, da, e);
      var p = map(g.h, (X / P - 1) / g.cols, (Y / P - 1) / g.rows);
      out[y * W + x] = px(img, p[0], p[1]);
    }
    return { g: out, w: W, h: H };
  }
  /* 주말 칸이 회색으로 칠해진 근무표라면, 칠해진 열이 달력의 주말과 맞는지 보고 격자가 옆으로 몇 칸 밀렸는지 알아낸다.
     weekend[c] = c번째 날이 토·일이면 true. 반환: 격자를 옮겨야 할 칸 수(0 이면 그대로). 칠이 없는 표면 0 */
  function columnShift(img, g, weekend) {
    var E = 3, n = 6, pt = patch(img, g, 0, g.rows, -E, g.cols + E, n), dark = [], c, k;
    for (c = 0; c < g.cols + 2 * E; c++) {
      var v = []; for (var y = 0; y < pt.h; y++) for (var x = 1; x < n - 1; x++) v.push(pt.g[y * pt.w + c * n + x]);
      v.sort(function (p, q) { return p - q; }); dark.push(255 - v[(v.length * 0.7) | 0]); // 글자가 아닌 바탕의 어둡기
    }
    var corr = function (sh) {
      var sx = 0, sy = 0, sxx = 0, syy = 0, sxy = 0, m = g.cols;
      for (c = 0; c < m; c++) { var a = dark[c + sh + E], b = weekend[c] ? 1 : 0; sx += a; sy += b; sxx += a * a; syy += b * b; sxy += a * b; }
      var den = Math.sqrt((m * sxx - sx * sx) * (m * syy - sy * sy)); return den > 1e-6 ? (m * sxy - sx * sy) / den : 0;
    };
    var c0 = corr(0), best = 0, bv = c0;
    for (k = -E; k <= E; k++) { var q2 = corr(k); if (q2 > bv) { bv = q2; best = k; } }
    return (best !== 0 && bv > 0.6 && bv - c0 > 0.25) ? best : 0;
  }
  /* ---- 표를 스스로 찾기 ----
     표의 선은 서로 이어진 가장 큰 검은 덩어리이고, 그 덩어리가 둘러싼 빈 곳 하나하나가 칸이다.
     칸의 가운데 점들을 바둑판처럼 이어 붙이면 사진이 돌아가 있거나 비스듬해도 표의 자리를 알 수 있다. */
  function findCells(img, k) {
    var W = img.w, H = img.h, n = W * H, g = img.g, I = new Float64Array((W + 1) * (H + 1)), x, y, i;
    for (y = 0; y < H; y++) { var s = 0; for (x = 0; x < W; x++) { s += g[y * W + x]; I[(y + 1) * (W + 1) + x + 1] = I[y * (W + 1) + x + 1] + s; } }
    var R = Math.max(6, Math.round(Math.max(W, H) / 90)), ink = new Uint8Array(n);
    for (y = 0; y < H; y++) for (x = 0; x < W; x++) {
      var x0 = Math.max(0, x - R), x1 = Math.min(W, x + R + 1), y0 = Math.max(0, y - R), y1 = Math.min(H, y + R + 1);
      var m = (I[y1 * (W + 1) + x1] - I[y0 * (W + 1) + x1] - I[y1 * (W + 1) + x0] + I[y0 * (W + 1) + x0]) / ((x1 - x0) * (y1 - y0));
      if (g[y * W + x] < m * k - 3) ink[y * W + x] = 1;
    }
    var lab = new Int32Array(n), st = new Int32Array(n), cur = 0, best = 0, bestExt = 0, top, p, q;
    for (i = 0; i < n; i++) if (ink[i] && !lab[i]) {
      cur++; top = 0; st[top++] = i; lab[i] = cur; var ax = W, bx = 0, ay = H, by = 0;
      while (top) {
        p = st[--top]; x = p % W; y = (p / W) | 0; if (x < ax) ax = x; if (x > bx) bx = x; if (y < ay) ay = y; if (y > by) by = y;
        for (var dy = -1; dy <= 1; dy++) for (var dx = -1; dx <= 1; dx++) { var xx = x + dx, yy = y + dy; if (xx < 0 || yy < 0 || xx >= W || yy >= H) continue; q = yy * W + xx; if (ink[q] && !lab[q]) { lab[q] = cur; st[top++] = q; } }
      }
      var e = (bx - ax) * (by - ay); if (e > bestExt) { bestExt = e; best = cur; }
    }
    if (!best) return [];
    var seen = new Uint8Array(n), out = [];
    for (i = 0; i < n; i++) if (lab[i] !== best && !seen[i]) {
      top = 0; st[top++] = i; seen[i] = 1; var c = 0, sx = 0, sy = 0, edge = false;
      while (top) {
        p = st[--top]; x = p % W; y = (p / W) | 0; c++; sx += x; sy += y; if (x === 0 || y === 0 || x === W - 1 || y === H - 1) edge = true;
        if (x > 0 && !seen[p - 1] && lab[p - 1] !== best) { seen[p - 1] = 1; st[top++] = p - 1; }
        if (x < W - 1 && !seen[p + 1] && lab[p + 1] !== best) { seen[p + 1] = 1; st[top++] = p + 1; }
        if (y > 0 && !seen[p - W] && lab[p - W] !== best) { seen[p - W] = 1; st[top++] = p - W; }
        if (y < H - 1 && !seen[p + W] && lab[p + W] !== best) { seen[p + W] = 1; st[top++] = p + W; }
      }
      if (!edge && c >= 60 && c < n / 100) out.push({ x: sx / c + 0.5, y: sy / c + 0.5, a: c });
    }
    return out;
  }
  function median(a) { a = a.slice().sort(function (p, q) { return p - q; }); return a[a.length >> 1]; }
  /* 칸들에 (줄, 열) 번호를 붙인다. 반환: [{x,y,i,j}] */
  function lattice(cells) {
    if (cells.length < 60) return null;
    /* 가장 흔한 크기 = 날짜 칸 */
    var as = cells.map(function (c) { return c.a; }).sort(function (a, b) { return a - b; }), bn = 0, ba = 0;
    as.forEach(function (a, i) { var j = i; while (j < as.length && as[j] <= a * 1.5) j++; if (j - i > bn) { bn = j - i; ba = as[(i + j) >> 1]; } });
    var B = Math.sqrt(ba) * 2, buck = {}, key = function (x, y) { return Math.floor(x / B) + ',' + Math.floor(y / B); };
    var use = cells.filter(function (c) { return c.a > ba * 0.35 && c.a < ba * 2.6; });
    use.forEach(function (c) { var k = key(c.x, c.y); (buck[k] = buck[k] || []).push(c); });
    var near = function (x, y, r) { var bd = r * r, bc = null; for (var a = -1; a <= 1; a++) for (var b = -1; b <= 1; b++) (buck[key(x + a * B, y + b * B)] || []).forEach(function (c) { var d = (c.x - x) * (c.x - x) + (c.y - y) * (c.y - y); if (d < bd) { bd = d; bc = c; } }); return bc; };
    /* 바둑판의 방향과 간격: 가장 가까운 이웃까지의 방향을 90도 단위로 접어 평균 낸다 */
    var cs = 0, sn = 0, vs = [];
    use.forEach(function (c) {
      var bd = 1e18, bv = null;
      for (var a = -1; a <= 1; a++) for (var b = -1; b <= 1; b++) (buck[key(c.x + a * B, c.y + b * B)] || []).forEach(function (o) { if (o === c) return; var dx = o.x - c.x, dy = o.y - c.y, d = dx * dx + dy * dy; if (d < bd) { bd = d; } if (d < B * B * 1.2) vs.push([dx, dy]); });
    });
    /* 이웃 방향 가운데 네 방향으로 가장 많이 겹치는 각도 */
    var hist = new Float32Array(90); vs.forEach(function (v) { var t = Math.atan2(v[1], v[0]) * 180 / Math.PI; t = ((t % 90) + 90) % 90; var d = Math.hypot(v[0], v[1]); hist[Math.floor(t) % 90] += 1 / (d * d); });
    var bt = 0, bh = -1, t; for (t = 0; t < 90; t++) { var h = 0; for (var q = -3; q <= 3; q++) h += hist[(t + q + 90) % 90]; if (h > bh) { bh = h; bt = t + 0.5; } }
    var th = (bt > 45 ? bt - 90 : bt) * Math.PI / 180, ux = Math.cos(th), uy = Math.sin(th);
    var step = function (ax, ay) { var ds = []; vs.forEach(function (v) { var al = v[0] * ax + v[1] * ay, ac = -v[0] * ay + v[1] * ax; if (al > 0 && Math.abs(ac) < 0.22 * al) ds.push(al); }); if (!ds.length) return 0; ds.sort(function (a, b) { return a - b; }); return ds[(ds.length * 0.35) | 0]; };
    var su = step(ux, uy), sv = step(-uy, ux); if (!su || !sv) return null;
    var done = [], starts = use.slice().sort(function (a, b) { return Math.abs(a.a - ba) - Math.abs(b.a - ba); });
    for (var s0 = 0; s0 < starts.length; s0++) {
      var c0 = starts[s0]; if (c0.g) continue;
      var comp = [c0], at2 = {}; c0.g = 1; c0.i = 0; c0.j = 0; c0.u = [ux * su, uy * su]; c0.v = [-uy * sv, ux * sv]; at2['0,0'] = c0;
      for (var hd = 0; hd < comp.length; hd++) {
        var c = comp[hd];
        [[0, 1], [0, -1], [1, 0], [-1, 0]].forEach(function (d) {
          var i = c.i + d[0], j = c.j + d[1]; if (at2[i + ',' + j]) return;
          var w = d[0] ? c.v : c.u, sg = d[0] + d[1], o = near(c.x + sg * w[0], c.y + sg * w[1], 0.3 * Math.min(Math.hypot(c.u[0], c.u[1]), Math.hypot(c.v[0], c.v[1])));
          if (!o || o.g || o.a < c.a * 0.6 || o.a > c.a * 1.6) return;
          var nw = [w[0] * 0.7 + sg * (o.x - c.x) * 0.3, w[1] * 0.7 + sg * (o.y - c.y) * 0.3];
          o.g = 1; o.i = i; o.j = j; o.u = d[0] ? c.u : nw; o.v = d[0] ? nw : c.v; at2[i + ',' + j] = o; comp.push(o);
        });
      }
      if (comp.length > done.length) done = comp;
      if (done.length > use.length / 2 || s0 > 400) break;
    }
    return done.length >= 60 ? done : null;
  }
  /* 여러 점으로 원근 변환을 맞춘다(최소제곱, 튀는 점 제외) */
  function fitMany(ps) {
    var keep = ps, h = null;
    for (var it = 0; it < 4; it++) {
      var A = [], b = [], i, j;
      for (i = 0; i < 8; i++) { A.push(new Array(8).fill(0)); A[i][i] = 1e-9; b.push(0); }
      var add = function (r, y) { for (i = 0; i < 8; i++) { b[i] += r[i] * y; for (j = 0; j < 8; j++) A[i][j] += r[i] * r[j]; } };
      keep.forEach(function (p) { add([p.u, p.v, 1, 0, 0, 0, -p.x * p.u, -p.x * p.v], p.x); add([0, 0, 0, p.u, p.v, 1, -p.y * p.u, -p.y * p.v], p.y); });
      h = solve(A, b);
      var er = ps.map(function (p) { var m = map(h, p.u, p.v); return Math.hypot(m[0] - p.x, m[1] - p.y); }), cut = Math.max(2, 3 * median(er));
      keep = ps.filter(function (p, k) { return er[k] <= cut; });
    }
    return h;
  }
  /* 사진에서 근무표를 찾는다. months: 후보 달 [{y,m,days,first}] 을 그럴듯한 순서로.
     반환: {rot: 시계 방향으로 몇 번 90도 돌려야 바로 서는지, taps: 네 귀퉁이 칸의 가운데(원래 사진 좌표), rows, month} 또는 null */
  function autoFind(img, protoList, months, dbg) {
    var L = null, ks = [0.86, 0.92, 0.78], a;
    for (a = 0; a < ks.length; a++) { var q = lattice(findCells(img, ks[a])); if (q && (!L || q.length > L.length * 1.1)) L = q; }
    if (!L) return null;
    var best = null, minDays = Math.min.apply(null, months.map(function (m) { return m.days; }));
    /* 네 방향을 모두 읽어 보고 글자가 가장 잘 읽히는 쪽을 고른다 */
    for (var rot = 0; rot < 4; rot++) {
      var pts = L.map(function (c) { return rot === 0 ? { r: c.i, c: c.j, x: c.x, y: c.y } : rot === 1 ? { r: c.j, c: -c.i, x: c.x, y: c.y } : rot === 2 ? { r: -c.i, c: -c.j, x: c.x, y: c.y } : { r: -c.j, c: c.i, x: c.x, y: c.y }; });
      var cnt = {}, rcnt = {}; pts.forEach(function (p) { cnt[p.c] = (cnt[p.c] || 0) + 1; rcnt[p.r] = (rcnt[p.r] || 0) + 1; });
      var ck = Object.keys(cnt).map(Number), rk = Object.keys(rcnt).map(Number).filter(function (r) { return rcnt[r] >= 6; });
      if (!rk.length) continue;
      var c0 = Math.min.apply(null, ck), c1 = Math.max.apply(null, ck), r0 = Math.min.apply(null, rk), r1 = Math.max.apply(null, rk), cols = c1 - c0 + 1, rows = r1 - r0 + 1;
      if (cols < minDays || rows < 2 || cols > 60 || rows > 70) continue;
      var h = fitMany(pts.map(function (p) { return { u: (p.c - c0 + 0.5) / cols, v: (p.r - r0 + 0.5) / rows, x: p.x, y: p.y }; }));
      var g = fitGrid(img, UNIT.map(function (d) { var m = map(h, d[0], d[1]); return { x: m[0], y: m[1] }; }), cols, rows, true), res = read(img, g, protoList);
      /* 칸마다: 아는 글자면 +, 모르는 글자면 -, 빈칸은 0 */
      var val = res.map(function (row) { return row.map(function (e) { return !e.f ? 0 : e.sim >= 0.8 && e.sure ? 1 : e.sim >= 0.7 ? 0.1 : -1; }); });
      var good = val.map(function (row) { var s = 0, n = 0; row.forEach(function (v) { if (v) n++; s += v; }); return n >= 5 ? s / n : 0; });
      /* 근무 줄이 이어진 가장 좋은 구간 */
      var bs = 0, ra = 0, rb = -1, run = 0, st = 0;
      for (var r = 0; r < rows; r++) { run += good[r] - 0.35 * (good[r] ? 1 : 0.3); if (run <= 0) { run = 0; st = r + 1; } else if (run > bs) { bs = run; ra = st; rb = r; } }
      if (dbg) dbg({ rot: rot, cols: cols, rows: rows, cells: L.length, q: g.quality, bs: bs, good: good.map(function (v) { return v.toFixed(1); }).join(' ') });
      if (rb >= ra && (!best || bs > best.bs)) best = { bs: bs, rot: rot, res: res, g: g, val: val, ra: ra, rb: rb, cols: cols, rows: rows };
    }
    if (!best) return null;
    /* 날짜 열: 아는 글자가 많은 열이 이어지고, 회색 칠이 주말과 맞는 자리와 달을 고른다 */
    var G = best.g, nr = best.rb - best.ra + 1, colv = [], dark = [], c2, k;
    var pt = patch(img, G, best.ra, best.rb + 1, 0, best.cols, 6);
    for (c2 = 0; c2 < best.cols; c2++) {
      var s = 0; for (r = best.ra; r <= best.rb; r++) s += best.val[r][c2]; colv.push(s / nr);
      var v = []; for (var y = 0; y < pt.h; y++) for (var x = 1; x < 5; x++) v.push(pt.g[y * pt.w + c2 * 6 + x]); v.sort(function (p, q) { return p - q; }); dark.push(255 - v[(v.length * 0.7) | 0]);
    }
    /* 둘레 열보다 뚜렷이 어두운 열 = 회색으로 칠한 열(주말, 공휴일) */
    var diff = dark.map(function (d, i) { return d - median(dark.slice(Math.max(0, i - 6), i + 7)); }), top = diff.slice().sort(function (p, q) { return q - p; })[3];
    /* 머리글의 요일은 7칸마다 같은 글자가 되풀이된다. 그런 열만 날짜 열이다 */
    var head = null, hn = 0;
    for (r = Math.max(0, best.ra - 3); r <= best.ra; r++) {
      var hr = best.res[r].map(function (e, i) { if (!e.f) return 0; var m = 0; [-28, -21, -14, -7, 7, 14, 21, 28].forEach(function (o) { var q = best.res[r][i + o]; if (q && q.f) m = Math.max(m, dot(e.f, q.f)); }); return m >= 0.8 ? 1 : 0; });
      var cnt2 = hr.reduce(function (p, q) { return p + q; }, 0); if (cnt2 > hn) { hn = cnt2; head = hr; }
    }
    if (hn < 18) head = null;
    var gray = diff.map(function (d) { return top > 12 && d > top * 0.5; }), pick = null;
    months.forEach(function (mo, mi) {
      for (var s0 = 0; s0 + mo.days <= best.cols; s0++) {
        var sc = -0.02 * mi, sum = 0, miss = 0;
        for (k = 0; k < best.cols; k++) {
          var d = k - s0, inside = d >= 0 && d < mo.days, wd = (mo.first + d) % 7;
          if (!inside) { sc -= (head ? 1.6 * head[k] : 0) + (head ? 0.7 : 1) * Math.max(0, colv[k]) + (gray[k] ? 1.5 : 0); continue; }
          sum += colv[k]; sc += head ? (head[k] ? 1 : -1.3) : colv[k];
          if (top > 12) { if (wd === 0 || wd === 6) { if (!gray[k]) { sc -= 1; miss++; } } else if (gray[k]) sc -= 0.35; } // 평일의 회색은 공휴일일 수 있다
        }
        if (!pick || sc > pick.sc) pick = { sc: sc, s0: s0, mo: mo, miss: miss, sum: sum / mo.days };
      }
    });
    if (dbg) dbg({ pick: pick, rowsFrom: best.ra, rowsTo: best.rb, colv: colv.map(function (v) { return v.toFixed(1); }).join(' '), gray: gray.map(Number).join(''), head: head && head.join('') });
    if (!pick || pick.sum < 0.3) return null;
    /* 그 자리만 다시 정확히 맞춰 읽고, 위아래의 머리글 줄과 빈 줄을 덜어 낸다 */
    var days = pick.mo.days, taps = function (g2, i0, r0, r1) { return [point(g2, i0 + 0.5, r0 + 0.5), point(g2, i0 + days - 0.5, r0 + 0.5), point(g2, i0 + days - 0.5, r1 + 0.5), point(g2, i0 + 0.5, r1 + 0.5)]; };
    if (nr < 2) return null;
    var g3 = fitGrid(img, cornersFromCenters(taps(G, pick.s0, best.ra, best.rb), days, nr), days, nr), res3 = read(img, g3, protoList);
    var known = res3.map(function (row) { var n = 0, all = 0; row.forEach(function (e) { if (e.f) { all++; if (e.sim >= 0.8 && e.code !== '?') n++; } }); return n >= 3 && n >= all * 0.5; });
    var t0 = 0, t1 = nr - 1; while (t0 < t1 && !known[t0]) t0++; while (t1 > t0 && !known[t1]) t1--;
    if (t1 - t0 < 1) return null;
    return { rot: best.rot, rows: t1 - t0 + 1, month: pick.mo, shaded: top > 12 && pick.miss <= 1, taps: taps(g3, 0, t0, t1) };
  }
  function pack(f) { var a = new Array(f.length); for (var i = 0; i < f.length; i++) a[i] = Math.round(f[i] * 255); return a; }
  function unpack(a) { var f = new Float32Array(a.length), n = 0, i; for (i = 0; i < a.length; i++) { f[i] = a[i]; n += a[i] * a[i]; } n = Math.sqrt(n) || 1; for (i = 0; i < f.length; i++) f[i] /= n; return f; }

  /* 근무표 글자의 견본(14×14 모양). 글자 모양일 뿐 근무표 내용은 들어 있지 않다 */
  var BUILTIN = [
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQCAAAAAAAAAAAAAAANNRMAAAAAAAAAAAAAACZOEwAAAAAAAAAAAAAAPT4GAAAAAAAAAAAAAAJQKAAAAAAAAAAAAAAAEE8YAAAAAAAAAAAAAAAqOQQAAAAAAAAAAAAABTwoAAAAAAAAAAAAAAAZTxMAAAAAAAAAAAAAAC9OAgAAAAAAAAAAAAABMjQAAAAAAAAAAAAAAAAOCgAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["연*", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAg8VEwkAAAYCAAAAAAAVKiUpJxESIQ0AAAAABSMaBxEnKyspEwAAAAAIJA4ABiMrKycQAAABAAYkGAIMJysrJw4AAhIAAhUqKSslFx4mCwAEHgAABhwfGgoACCIKAAAUAAANGQQAAAACDgUAAAUAABUnDwcFAAAAAAAAAAAACiMlJSQhIBYDAAAAAAAABQwOEBAQCwEAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["D", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADBwcBAAAAAAAAAAAABiMuLSMWBAAAAAAAAAATMyggLDQeAwAAAAAAABcxDQEFIjERAAAAAAAAFy4GAAALKxkBAAAAAAAXLAQAAAEfGwIAAAAAABYrBAAAAiAbAgAAAAAAFysEAAENKxgBAAAAAAAWMRUFFCosDQAAAAAAAAwtMywvKhMBAAAAAAAAAA8dHhYKAQAAAAAAAAAAAAEBAQEAAAAAAA=="],
    ["D", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAKGBoYEQQAAAAAAAAAASI1MTI0IAMAAAAAAAADKSILDRsvGQEAAAAAAAQqGAAAASIsBgAAAAAABCoXAAAAGTELAAAAAAAFKhcAAAAXMgsAAAAAAAUrFwAAABwuCAAAAAAABSsbAQIOLCACAAAAAAADKS8gIzAqCQAAAAAAAAATJiglHQsAAAAAAAAAAAABAQAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/*", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQAAAAAAAAAAAAAABCE9FwAAAAAAAAABAQAfXGdLCwAAAAAAAAQAABZVZ0sHAAAAAAAABgAABTBKLAEAAAAAAAICAAAAAgQCAAAAAAAAAwAAAAAAAAAAAAAAAAABAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["E", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAChodHRsJAAAAAAAAAAMpOy4rKRAAAAAAAAAACTQqBQQDAQAAAAAAAAALNigBAAAAAAAAAAAAAAw3OCMgFgIAAAAAAAAACzc3IR8WAgAAAAAAAAAKNiUAAAAAAAAAAAAAAAo1JAAAAAAAAAAAAAAABzA2IB4bDAAAAAAAAAABFCYpKSgSAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["N", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJBwAAAAEAAAAAAAAAASgpBwAAFAkAAAAAAAACLTofAAAkEgAAAAAAAAEsOzUDACYSAAAAAAAAACouNBQBKBMAAAAAAAAAJxAMNB0wEwAAAAAAAAAmDgAvODkTAAAAAAAAACYOABU2OhQAAAAAAAAAIQsAAiI5EwAAAAAAAAAJAgAABxgGAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/*", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHDwAAAAAAAAAAAAAAABMYAAAAAAAAAAAAAAAAFwsAAAYIAAAAAAAAAAMYAgAONDkPAAAAAAAAESAAAC5TUzgGAAAAAAEoGwAAIlFULwEAAAAABjMSAAAROD8dAAAAAAARMAYAAAEEBwMAAAAAAB4kAQAAAAAAAAAAAAAADQoAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/*", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAChQAAAUiHwQAAAAAAAAXHQADLFpZJgAAAAAAABgHAAQ1X18xAAAAAAAADQEAABtWVyMAAAAAAAAEAAAAAhITCAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMCAAAAAAAAAAAAAAAACQQAAAAAAAAAAAAAAAUgAAAAAAAAAAAAAAAANz4AAAAAAAAAAAAAAABmKQAAAAAAAAAAAAAAAmwLAAAAAAAAAAAAAAA1QQAAAAAAAAAAAAAAAWAXAAAAAAAAAAAAAAAccwEAAAAAAAAAAAAAABUrAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["연*", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACCxQTBwEDCwQAAAAAAAojJCUiFBknEQAAAAAAERgGCiQqKysSAAAAAAARDwAAHCsrKxIAAAgTABIWAgckKysrEAAGHikACiQoKiMWHCoQAAckKwABFiAYCQEJIw4ABB0qAAYbCQAAAAIJBAABBwwACiYXAwEBAAAAAAAAAAAEGCMhICAgGwYAAAAAAAABBg0PDw8JAQAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACGQYAAAAAAAAAAAAAABhDAwAAAAAAAAAAAAAASEQAAAAAAAAAAAAAAABcHQAAAAAAAAAAAAAABlECAAAAAAAAAAAAAAAuLgAAAAAAAAAAAAAAAlMRAAAAAAAAAAAAAAAcZwAAAAAAAAAAAAAAADtPAAAAAAAAAAAAAAAAGhQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHhAAAAAAAAAAAAAAAAZBDwAAAAAAAAAAAAAALEkBAAAAAAAAAAAAAABSMAAAAAAAAAAAAAAAAV8VAAAAAAAAAAAAAAAdRwAAAAAAAAAAAAAAADwoAAAAAAAAAAAAAAAMXwcAAAAAAAAAAAAAAC1jAAAAAAAAAAAAAAAAFh8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAEBAAAAAAAAAAAAAAADIxMAAAAAAAAAAAAAABVSGwAAAAAAAAAAAAAAL00KAAAAAAAAAAAAAABMNgAAAAAAAAAAAAAAA1kfAAAAAAAAAAAAAAAbQwUAAAAAAAAAAAAAADEtAAAAAAAAAAAAAAANSRQAAAAAAAAAAAAAACZYAgAAAAAAAAAAAAAAKTcAAAAAAAAAAAAAAAAHBwAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMCAAAAAAAAAAAAAAABNA8AAAAAAAAAAAAAABRRBAAAAAAAAAAAAAAANzoAAAAAAAAAAAAAAAAoBwAAAAAAAAAAAAAAASgAAAAAAAAAAAAAAAA8JQAAAAAAAAAAAAAABHEEAAAAAAAAAAAAAAAmbAAAAAAAAAAAAAAAAFhNAAAAAAAAAAAAAAAAGgwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["D*", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABDxQVDAEAAAAAAAAAABIwGiQxJwEAAAAAAAAACQsAAAkvDAAAAAAAAAACAgAAABQiAg4qIAIAAAICAAAABSwEKkpDGQEAAgIAAAAFHgEjSkYWAAACAgAAABIUABAxLw8AARgOAAAHIgYAAAAAAAADLTsoLiEQAAAAAAAAAAAHGCAXBQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["83", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABxIUDQMAAg0VEQUAAAUeIh8lFQEQIh4lGgQADyIJBBkiAxYRAxQmDgAPJA4JHiIBAwEBFSYOAAwnJSMoHQAAARAkIggADyYcGCUgAAABDiElCwAUHgQBFScDAQAADCUUABQaAQAQJw4aCAAGIhYADSMTECEfBR0dDhglDgACEx4fGAkACBkeHA8CAAAAAgMAAAAAAAIBAAAAAAAAAAAAAAAAAAAAAA=="],
    ["D", "AQEBAQEBAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQMEAwAAAAAAAAAAAAQYJSckEwIAAAAAAAAAETMoHCQtGgIAAAAAAAAZNBMBBCIxCwAAAAAAABoxDwAAEzQPAAAAAAAAGjANAAANNBEAAAAAAAAbLQsAAA40DgAAAAAAABsvDQABGywIAAAAAAAAGzQdDxkuGgEAAAAAAAATMC8sLRwFAAAAAAAAAAMOEQ4MAwAAAAAAAAAAAAABAQAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACAAAAAAAAAAAAAAAAAAIAAAAAAAAAAAAAAAATAAAAAAAAAAAAAAAAH1EAAAAAAAAAAAAAAABmTQAAAAAAAAAAAAAAAGQeAAAAAAAAAAAAAAAaXgAAAAAAAAAAAAAAAE02AAAAAAAAAAAAAAAAZQcAAAAAAAAAAAAAAAAnAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFFgEAAAAAAAAAAAAAACRSAQAAAAAAAAAAAAAAUz8AAAAAAAAAAAAAAABnFAAAAAAAAAAAAAAADFQAAAAAAAAAAAAAAAA6IwAAAAAAAAAAAAAAAEcGAAAAAAAAAAAAAAAWOQAAAAAAAAAAAAAAAE89AAAAAAAAAAAAAAAAORkAAAAAAAAAAAAAAAACAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAUBAAAAAAAAAAAAAAAUOg0AAAAAAAAAAAAAADJGCgAAAAAAAAAAAAAASDAAAAAAAAAAAAAAAApSGwAAAAAAAAAAAAAAHEMKAAAAAAAAAAAAAAE1KwAAAAAAAAAAAAAAD0gbAAAAAAAAAAAAAAAmUwcAAAAAAAAAAAAAAjpFAAAAAAAAAAAAAAAHPSkAAAAAAAAAAAAAAAEPBgAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["E", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAg0TEhAHAAAAAAAAAAAZOT08OhsAAAAAAAAAAyozEQ4NBAAAAAAAAAAELSoAAAAAAAAAAAAAAAYxOBcTCwAAAAAAAAAABjI/MS0hAwAAAAAAAAAFMC8IAwEAAAAAAAAAAAUwIgAAAAAAAAAAAAAABS80DwwJAgAAAAAAAAABGC0rKCUOAAAAAAAAAAAAAQEBAQAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/*", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADAAAAAAAAAAAAAAAAAQUAAAAAAAAAAAAAAAAFBQAAAwgBAAAAAAAAARcMAAIwRyQCAAAAAAAFHQcADFdcTBAAAAAAABAgAAAIUFxDBQAAAAAAGRgAAAIyQywBAAAAAAIeCQAAAAEFAwAAAAAABxgAAAAAAAAAAAAAAAABBAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJRsAAAAAAAAAAAAAAABZIQAAAAAAAAAAAAAAAy0EAAAAAAAAAAAAAAAEAAAAAAAAAAAAAAAAAEcAAAAAAAAAAAAAAAA1awAAAAAAAAAAAAAAAGlCAAAAAAAAAAAAAAAGcBAAAAAAAAAAAAAAABQ9AAAAAAAAAAAAAAAAAwMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOAAAAAAAAAAAAAAAAEzoAAAAAAAAAAAAAAAAyKwAAAAAAAAAAAAAACkMdAAAAAAAAAAAAAAAdVgoAAAAAAAAAAAAAADpNAAAAAAAAAAAAAAAOTToAAAAAAAAAAAAAABZWJAAAAAAAAAAAAAAAJEMKAAAAAAAAAAAAAAA2MgAAAAAAAAAAAAAAADoTAAAAAAAAAAAAAAAADgAAAAAAAAAAAA=="],
    ["/", "AAAAAAoAAAAAAAAAAAAAAAAAJgAAAAAAAAAAAAAAABEtAAAAAAAAAAAAAAAANCAAAAAAAAAABAQAAAtBCwAAAAAAAAAREQAAIDAAAAAAAAAAABwcAAAcEwAAAAAAAAAAJiYAEzkAAAAAAAAAAAArKwAvPQAAAAAAAAAAACsrADweAAAAAAAAAAAAMSsABAAAAAAAAAAAAABMKwAAAAAAAAAAAAAAAFYrAAAAAAAAAAAAAAAAHQ4AAAAAAAAAAAAAAAAAAA=="],
    ["D", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABAsMzMrEQAAAAAAAAAFJycXFyk4DgAAAAAAAAcrDAAAAiYlAAAAAAAABysHAAAAFigAAAAAAAALLwcAAAAKIgAAAAAAABEtAAAAABIfAAAAAAAAES0AAAADLB8AAAAAAAAeNRUREy0wCwAAAAAAAA4nOkRAJggAAAAAAAAAAAUPEQ4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["D", "AAAAAAAAAAAAAAAAAAAAAAAFBwcFAAAAAAAAAAAABCQtLiwUAwAAAAAAAAANLCIiLjgZAAAAAAAAAA0VAQAGMjUJAAAAAAAACgsAAAAcQBIAAAAAAAAKBgAAABVAFQAAAAAAAAoGAAAAHj4QAAAAAAAEDQYAAAIsNAcAAAAAAAwTEhARITcYAQAAAAAAAg4rODg5FQIAAAAAAAAABBYbGxIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABkAAAAAAAAAAAAAAAARRAAAAAAAAAAAAAAAAExMAAAAAAAAAAAAAAANZSIAAAAAAAAAAAAAADNUAAAAAAAAAAAAAAAAWSIAAAAAAAAAAAAAADNlAAAAAAAAAAAAAAAAMzAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARSkAAAAAAAAAAAAAAA5cEgAAAAAAAAAAAAAAPmEAAAAAAAAAAAAAAABTJQAAAAAAAAAAAAAAAEUAAAAAAAAAAAAAAAAlKQAAAAAAAAAAAAAAAEocAAAAAAAAAAAAAAAfYQAAAAAAAAAAAAAAABw3AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["83", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJGhcGAAIVHRsOAQAAAAkdLBsCECkjKSoMAAAAAAMcJAkTEQQTLRQAAAAEEiYgBQEAAxotEgAAAAwnLxoCAAMYKykMAAAABRkrHgMAAg4lLBAAAAAAAhkkCQIAAA0qFQEAAAACGCUdHwYACCYVAgAABxkoFw0jIhcgJg0BAAAJHBYFAQwgIyAQAwAAAAECAQAAAAACAgAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["D*", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACBAQEAsAAAAAAAAAAAAmJRYlLBYAAAAAAAAAACEAAAAFMQsAAAAAAAAAIQAAAAAlHQAPJh0HAAAhAAAAABYsBTNCQh0AABsAAAAAFhYALEJCFgAAEAAAAAAdDwAWLCUHAAAdBQAACxYAAAAAAAAAADEzLCwlAAAAAAAAAAAADBsdEAUAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["D", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAANISIeFwQAAAAAAAAAAis3KjM/JAEAAAAAAAADKRABBhc2FAAAAAAAAAQlAwAAASgnAAAAAAAABiQAAAAAHikAAAAAAAAHJgIAAAAaKAAAAAAAAAsqAwAAACIfAAAAAAAADjEMAAgbLQwAAAAAAAANOTMmMzkYAQAAAAAAAAEaKCggEQMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAA5JgAAAAAAAAAAAAAAADkmAAAAAAAAAAAAAAAAOSYAAAAAAAAAAAAAAAA5JgAACgAAAAAAAAAAADkmAA0zAAAAAAAAAAAAOSYAMzMAAAAAAAAAAAA5JgBADQAAAAAAAAAAAB0AAEAAAAAAAAAAAAANCgAAEwAAAAAAAAAAACYAAAAAAAAAAAAAAAAAJgAAAAAAAAAAAAAAAAAmAAAAAAAAAAAAAAAACjMAAAAAAAAAAAAAAAAdTQAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACcAAAAAAAAAAAAAAAA6DgAAAAAAAAAAAAAAAGEAAAAAAAAAAAAAAAATJwAAAAAAAAAAAAAAAHQ6AAAAAAAAAAAAAAAddBMAAAAAAAAAAAAAAEFIAAAAAAAAAAAAAAAAOgAAAAAAAAAAAAAAAA5BAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["83", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAEGRwMAAAIFhgWBgAAAAUWIiYLACUrIC0cAAAAAAAGJBoAIgwBHCQAAAAABhMsEwADAAYiJAAAAAUiLS4NAAADIDAeAAAABRYdLBAAAAMYKiIAAAAAAAMkGwAAAAISJgUAAAAAAiIcDhYCAAolCAAAAxAdKgsILR0WIyAAAAAIJSQQAAAaJCceDAAAAAMIAwAAAAADBAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAADDAAAAAAAAAAAAAAAAA2PQAAAAAAAAAAAAAAAD0gAAAAAAAAAAAAAAAMNgAAAAAAAAAAAAAAADBJAAAAAAAAAAAAAAAAQTAAAAAAAAAAABAAABhRAAAAAAAAAAAAMAAAMFEAAAAAAAAAAAAwAAAtGAAAAAAAAAAAADAAAAAAAAAAAAAAAAAAMAAAAAAAAAAAAAAAAAAwAAAAAAAAAAAAAAAAADAAAAAAAAAAAAAAAAAAIA=="],
    ["D*", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAGExMFAAAAAAAAAAAAABAxMTEZAAAAAAAAAAAAAAAAEzEfAAAAAAAAAAAAAAAACDEAAAYZBgAAAAAAAAAAMQAIMUolAAAAAAAAAAAxAAg+SjEAAAAAAAAAACkAADhKJQAAAAAAAAAZJQAADhMJAAAACBkZHykIAAAAAAAAAAAMLiscBgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAB4XAAAAAAAAAAAAAAAAHhcAAAgXAAAAAAAAAAAeFwAAHikAAAAAAAAAAB4XAAA9FwAAAAAAAAARNQsAADMAAAAAAAAAABc9AAAAHgAAAAAAAAAAFz0AAAAAAAAAAAAAAAAXPQAAAAAAAAAAAAAAABc9AAAAAAAAAAAAAAAAIj0AAAAAAAAAAAAAAAAuPQAAAAAAAAAAAAAAAC49AAAAAAAAAAAAAAAALj0AAAAAAAAAAAAAAAAuPQAAAA=="],
    ["D", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMEhIFAAAAAAAAAAAAADFKSjEIAAAAAAAAAAAAEhIZMzcSAAAAAAAAAAAAAAAGMTEAAAAAAAAAAAAAAAAZQgAAAAAAAAAAAAAAABlKAAAAAAAAAAAAAAAAGTkAAAAAAAAAAAAAAAUxJQAAAAAAEhIAAAAIMTEIAAAAAAAZGQAlKisqBgAAAAAAABkZABAGAAAAAAAAAAAAGRkAAAAAAAAAAAAAAAAZGQ=="],
    ["N", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJAAAAAAAAAAAAAAAAADAQAAAADAAAAAAAAAAANjAGAAAkAAAAAAAAAAA2SBgAECoAAAAAAAAAADBAMAAYJAAAAAAAAAAADAgwGCAkAAAAAAAAAAAAABBAQCQAAAAAAAAAAAAAAEJIJAAAAAAAAAAAAAAAKEgkAAAAAAAAAAAAAAAGHg0AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["N", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABEUAQAAAwcAAAAAAAAAJTQSAAAQHwAAAAAAAAAlNykJABwgAAAAAAAAACU3Nx8AHyAAAAAAAAAAJSgnLwIfIAAAAAAAAAAlFQYnKy8gAAAAAAAAACUSABU3NyAAAAAAAAAAJRIABTA3IAAAAAAAAAAhDgAAGzUYAAAAAAAAAAYBAAADDAUAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAoAAAAAAAAAAAAAAAAdHQAAAAAAAAAAAAAADkgWAAAAAAAAAAAAAAAmVgAAAAAAAAAAAAAABUFBAAAAAAAAAAAAAAAWViYAAAAAAAAAAAAAACRNEwAAAAAAAAAAAAAAOTAAAAAAAAAAAAAAAApIHQAAAAAAAAAAAAAAK0EHAAAAAAAAAAAAAAA5KwAAAAAAAAAAAAAAAA4LAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAREwAAAAAAAAAAAAAAADQ6AAAAAAAAAAAAAAAANDUAAAAAAAAAAAAAAAA0JwAAAAAAAAAAAAAAADQnAAAAAAAAAAAAAAAANCcAAAAAAAAAAAAAAAA0JwAAAAAAAAAAAAAAADQgAAAAAAAAAAAAAAAANBMAAAAAAAAAAAAAAAA0EwAAAAAAAAAAAAAAEUUTAAAAAAAAAAAAAAAaTRMAAAAAAAAAAAAAABpNEwAAAAAAAAAAAAAAGk0TAAAAAA=="],
    ["D", "AAAAAAAAAAAAAAAVAAAAAAAAAAAAAAAADikAABAQBAAAAAAAAAAVLwAANz4kBwAAAAAAABUvAAAKECcpBAAAAAAAFS8AAAAACjcQAAAAAAAVLwAAAAAAKRAAAAAAACIpAAAAAAApEAAAAAAAKR8AAAAABTAQAAAAAAApHwAAAAAbKQQAAAAAACkfAAAVHC8OAAAAAAAAKR8AAC8kDAAAAAAAAAApGwAAAAAAAAAAAAAAACkQAAAAAAAAAAAAAAAFMBAAAA=="],
    ["D", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAALDgAAAAAAAAAAAAAAACpLOC8JAAAAAAAAAAAAECMqTjgFAAAAAAAAAAAAAAAcSxUAAAAAAAAAAAAAAAA4IwAAAAAAAAAAAAAAADgjAAAAAAAAAAAAAAAAOBUAAAAAAAAAAAAAABU4CwAAAAAAAAAAAAATQhwAAAAAAAAAAAAgQEAVAAAAAAAAAAAAAA4cCQAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["D", "AAAAAAAAAAAAAAAADAwAAAAAAAAAAAAAAAASEgkcHBwKAAAAAAAAABISEisqNy4SAAAAAAAAEhIFBQMSLS4JAAAAAAASEgAAAAASNxkAAAAAABISAAAAAA43JQAAAAAJHxIAAAAADjcfAAAAAA4lEgAAAAASNxIAAAAADiUMAAAACSoqCQAAAAAOJQAMJSUxKgYAAAAAAA4lAA4qKiAKAAAAAAAADiUAAAAAAAAAAAAAAAAOJQAAAAAAAAAAAAAAAA4lAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFSsAAAAAAAAAAAAAAAA5QgAAAAAAAAAAAAAAEE4rAAAAAAAAAAAAAAAkQgkAAAAAAAAAAAAAADkvAAAAAAAAAAAAAAATRxMAAAAAAAAAAAAAACZAAAAAAAAAAAAAAAAQRysAAAAAAAAAAAAAACtVFQAAAAAAAAAAAAAAK0AFAAAAAAAAAAAAAAAcHAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAEwoAAAAAAAAAAAAAAAdIFgAAAAAAAAAAAAAAHToAAAAAAAAAAAAAAAc6JAAAAAAAAAAAAAAAHVcTAAAAAAAAAAAAAAAwVwAAAAAAAAAAAAAADk0wAAAAAAAAAAAAAAAdVx0AAAAAAAAAAAAAADFBBwAAAAAAAAAAAAAAQScAAAAAAAAAAAAAAAAhDgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["/", "AAAAAAAAADgTAAAAAAAAAAAAAAAAVBwAAAAAAAAAAAAAAA5UHAAAAAAAAAAAAAAAHEsTAAAAAAAAAAAAAAAcOAAAAAAAAAAAAAAAABw4AAAAAAAAAAAAAAAAHDgAAAAAAAAAAAAAAAAcOAAAAAAAAAAAAAAAABwlAAAAAAAAAAAAAAAAMRwAAAAAAAAAAAAAAAA4HAAAAAAAAAAAAAAAADgcAAAAAAAAAAAAAAAAOBwAAAAAAAAAAAAAABNLEwAAAAAAAA=="],
    ["/", "AAAAAAAAAAkaBgAAAAAAAAAAAAAAGk0TAAAAAAAAAAAAAAAaQQoAAAAAAAAAAAAAACs0AAAAAAAAAAAAAAAANDQAAAAAAAAAAAAAAAA0NAAAAAAAAAAAAAAAADQ0AAAAAAAAAAAAAAAANBoAAAAAAAAAAAAAAAA0GgAAAAAAAAAAAAAAADoaAAAAAAAAAAAAAAAATRoAAAAAAAAAAAAAAABNGgAAAAAAAAAAAAAAAEURAAAAAAAAAAAAAAAANAAAAAAAAA=="],
    ["/", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABwLQAAAAAAAAAAAAAALZwWAAAAAAAAAAAAAABDcAAAAAAAAAAAAAAAAEMtAAAAAAAAAAAAAAAAEQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="],
    ["83", "AAAAAAAAAAAAAAAVCwAAAAAAAAAAAAAAAB8RAAAACRsgGQkAAAAEIhEAAAMhLSQvJQAAAAglDgAHBhwLAR0wBwAACCQGAAMAAAAIJzADAAAIHwAAAAAACyYyJwAAAAgfAAAAAAAIHS8qAAAACx8AAAYAAAACGS0GAAAWJAAABhkTAAAOLAcAABkmAAAAEygUFSolAAAAGSQAAAAEGSQmGwkAAAAZIAAAAAAAAAAAAAAAABkgAAAAAAAAAAAAAAAAGSAAAA=="],
    ["83", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAEBgADFSIiFQMAAAAAABEiABUuIigzFQAAAAAAESYAFhUADS8aAAAAAAARIgAAAAAcMxoAAAAGABEaAAAAETMzEQAAABEAESIAAAAGIjMVAAAAEQARKwYEAAAGKCIAAAARABEtFSYJAAQmIAAAABEAERoGJigcKDMVAAAAEQAEAwAKIiYiFQMAAAARAAAAAAAAAAAAAAAAABEAAAAAAAAAAAAAAAAAEQ=="],
    ["83", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAIEAAACBUZGQoAAAAAABEvCwQoLSItIgAAAAAABCMeCiINABUmAAAAAAALLxcAAAAGIiYAAAAAABEzEQAAACgzJgAAAAAAETMXAAAAFygqBgAAAAAGJiIAAAAABioRAAAAAAQjGRMeBAAEIwgAAA0AES8LETMoFygiAAAAEQAIEAADFSImHgoAAAARAAAAAAAAAAAAAAAAABEAAAAAAAAAAAAAAAAAEQ=="],
    ["/*", "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADgAAAAAAAAAAAAAAAA4uAAAAAAAAAAAAAAAAECMAAAAAAAAAAAAAAAAcEgAACSMJAAAAAAAAADESAAk3UzcHAAAAAAAJKgAACUFTSg4AAAAAABwqAAAAN1M3AAAAAAAAMRoAAAAVGhwAAAAAAAc3DgAAAAAAAAAAAAAAAA4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=="]
  ];
  function b64(s) { var t = atob(s), a = new Array(t.length); for (var i = 0; i < t.length; i++) a[i] = t.charCodeAt(i); return a; }
  /* 기본 견본 + 사용자가 고쳐서 배운 견본([{code, f:[0..255]}]) */
  function protos(learned) {
    var out = BUILTIN.map(function (p) { return { code: p[0], f: unpack(b64(p[1])) }; });
    (learned || []).forEach(function (p) { if (p && typeof p.code === 'string' && p.f && p.f.length === F * F) out.push({ code: p.code, f: unpack(p.f) }); });
    return out;
  }
  root.DutyReader = { homography: homography, map: map, cornersFromCenters: cornersFromCenters, fitGrid: fitGrid, point: point, columnShift: columnShift, autoFind: autoFind, countRows: countRows, read: read, patch: patch, pack: pack, protos: protos };
  if (typeof module !== 'undefined') module.exports = root.DutyReader;
})(typeof self !== 'undefined' ? self : globalThis);
