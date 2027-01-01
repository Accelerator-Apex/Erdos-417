# K-2SO (jo_lp5 = jo_lp3 + UPWARD rows (t<0 in files): nu(A)/t + nu(t*{c: h_t(c)<h_t(j)}) <= 1, A = {d lift: h_t(d)>=h_t(j)}; warm start from argv[8]): Josepho-type weights by LP with row AND column generation (float HiGHS); output rational weights for
# exact evaluation by jo_eval2.py. Usage: jo_lp2.py y D Tmax Jmax iters out.txt [Btarget_D]
# Btarget_D: the D at which the weights will be used (sets the star cost B in the objective); default D.
import sys, os, time
import numpy as np
from fractions import Fraction
import scipy.sparse as sp
from scipy.optimize import linprog
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import jo_eval as JE
y, D, Tmax, Jmax, iters = map(int, sys.argv[1:6]); out = sys.argv[6]
Bt = float(sys.argv[7]) if len(sys.argv) > 7 else None
t0 = time.time()
a, Bsc = JE.build(y, D); B = Bsc / JE.SC if Bt is None else Bt
keys = np.array(sorted(a), dtype=np.int64); n = len(keys)
aI = [a[int(k)] for k in keys]; aF = np.array(aI, dtype=np.float64)
L = 1 - keys / aF; inv = 1.0 / keys
print("states", n, "B used", B, flush=True)
tcache = {}
def tdata(t):
    if t not in tcache:
        td = keys * t
        idx = np.searchsorted(keys, td); idx[idx >= n] = n - 1
        lift = keys[idx] == td
        h = np.where(lift, aF / np.where(lift, aF[idx], 1.0), 0.0)
        tcache[t] = (idx, lift, h)
        if len(tcache) > 64: tcache.pop(next(iter(tcache)))
    return tcache[t]
def FG(t, j):
    idx, lift, h = tdata(t)
    if j == 0: F = np.ones(n, bool)
    else:
        hj = a[j] / a[t * j]
        F = (~lift) | (keys == j) | (h < hj * (1 - 1e-12))
        near = lift & (np.abs(h - hj) <= hj * 1e-12) & (keys != j)
        for i in np.flatnonzero(near): F[i] = aI[i] * a[t * j] < a[j] * aI[idx[i]]
    G = np.zeros(n, bool); G[idx[lift & F]] = True
    return F, G
def colvec(t, j):
    # returns (M, cost): constraint -alpha + sum w M - z <= -L
    if t > 0:
        F, G = FG(t, j); return F / t - G.astype(float), B / t
    t = -t; idx, lift, h = tdata(t)
    hj = a[j] / a[t * j]
    low = lift & (h < hj * (1 - 1e-12))
    near = lift & (np.abs(h - hj) <= hj * 1e-12)
    for i in np.flatnonzero(near): low[i] = aI[i] * a[t * j] < a[j] * aI[idx[i]]
    Aset = lift & ~low
    M = -(Aset / t); np.subtract.at(M, idx[low], 1.0)
    return M, 1.0
# candidate selectors
JOS = [(2,12),(2,24),(2,96),(2,100),(2,110),(2,136),(2,160),(4,1),(4,8),(4,22),(4,28),(4,42),(4,58),(4,110),(4,126),
  (4,130),(6,1),(16,12),(16,32),(44,4),(46,0),(54,6),(64,1),(64,8),(92,0),(104,0),(148,0),(164,0),(166,0),(172,0),
  (178,0),(184,1),(184,0),(190,0),(196,0),(208,1),(208,0),(212,0),(226,0),(228,0),(294,1),(328,1),(342,1),(348,1),
  (424,1),(460,1),(468,1),(476,1),(486,1),(492,1)]
cand = set(JOS)
for t in range(2, Tmax + 1):
    cand.add((t, 0))
    idx, lift, h = tdata(t)
    for c in keys[(keys <= Jmax) & lift]: cand.add((t, int(c)))
for t in range(2, 301):
    idx, lift, h = tdata(t)
    for c in keys[(keys <= Jmax) & lift]: cand.add((-t, int(c)))
cand = sorted(cand); print("candidates", len(cand), "t %.1f" % (time.time() - t0), flush=True)
cols = list(JOS)
if len(sys.argv) > 8:
    cols = []
    for l in open(sys.argv[8]).read().split('\n')[1:]:
        if l.strip(): t, j, _, _ = map(int, l.split()); cols.append((t, j))
rows = np.flatnonzero(keys <= 3000)
def save(best, out):
    full, alpha, w, cols = best
    Wq = [(t, j, Fraction(int(w[k] * 1e12), 10**12)) for k, (t, j) in enumerate(cols) if int(w[k] * 1e12) > 0]
    aq = Fraction(round(alpha * 1e12), 10**12)
    with open(out, 'w') as f:
        f.write("%d/%d\n" % (aq.numerator, aq.denominator))
        for t, j, q in Wq: f.write("%d %d %d %d\n" % (t, j, q.numerator, q.denominator))
best = None
for it in range(iters):
    m = len(rows); K = len(cols)
    M = np.empty((m, K))
    for k, (t, j) in enumerate(cols):
        v, cst = colvec(t, j); M[:, k] = v[rows]
    c = np.concatenate([[1 - B], np.array([colvec(t, j)[1] for t, j in cols]), inv[rows]])
    Aub = sp.hstack([sp.csr_matrix(-np.ones((m, 1))), sp.csr_matrix(M), -sp.identity(m)]).tocsr()
    r = linprog(c, A_ub=Aub, b_ub=-L[rows], bounds=[(0, 1)] + [(0, None)] * (K + m), method='highs')
    alpha = r.x[0]; w = r.x[1:1 + K]; pi = -r.ineqlin.marginals   # >= 0, a state law on rows
    # full evaluation (float)
    R = np.zeros(n)
    for k, (t, j) in enumerate(cols):
        if w[k] > 1e-12:
            R += w[k] * colvec(t, j)[0]
    E = L - alpha + R
    Cw = float(sum(w[k] / t for k, (t, j) in enumerate(cols) if t > 0))
    Ow = float(sum(w[k] for k, (t, j) in enumerate(cols) if t < 0))
    full = alpha + Ow + np.sum(np.maximum(E, 0) * inv) + (1 - alpha + Cw) * B
    print("it", it, "rows", m, "cols", K, "LP", r.fun, "full", full, "nnz", int(np.sum(w > 1e-12)),
          "t %.1f" % (time.time() - t0), flush=True)
    if best is None or full < best[0]:
        best = (full, alpha, w.copy(), list(cols)); save(best, out); print('   saved', out, flush=True)
    # column pricing
    have = set(cols); newc = []
    for (t, j) in cand:
        if (t, j) in have: continue
        v, cst = colvec(t, j)
        rc = cst + np.dot(pi, v[rows])
        if rc < -1e-9: newc.append((rc, (t, j)))
    newc.sort(); add_c = [tj for _, tj in newc[:300]]
    # row generation
    contrib = np.maximum(E, 0) * inv; contrib[rows] = 0
    add_r = np.argsort(-contrib)[:3000]; add_r = add_r[contrib[add_r] > 1e-13]
    print("   add cols", len(add_c), "(of", len(newc), ") add rows", len(add_r), flush=True)
    if not add_c and not len(add_r): break
    cols += add_c; rows = np.union1d(rows, add_r)
full, alpha, w, cols = best
Wq = [(t, j, Fraction(int(w[k] * 1e12), 10**12)) for k, (t, j) in enumerate(cols) if int(w[k] * 1e12) > 0]
aq = Fraction(round(alpha * 1e12), 10**12)
with open(out, 'w') as f:
    f.write("%d/%d\n" % (aq.numerator, aq.denominator))
    for t, j, q in Wq: f.write("%d %d %d %d\n" % (t, j, q.numerator, q.denominator))
print("written", out, len(Wq), "weights, best float full", full, "t %.1f" % (time.time() - t0), flush=True)
