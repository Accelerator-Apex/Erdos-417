# (RATIONAL dilations t = a/b: file lines 'J a b j num den'; row nu(G) <= (b/a) nu(F),
#  G(e)=F(e*b/a) for e*b/a in S, F(d)=1 if a*d/b not in S or d=j or h(d)<h(j), h(c)=a(c)/a(a c/b)) (jo_fast2 = jo_fast + UPWARD rows, t<0: weight w on nu(A)/t + nu(t*{c lift: h_t(c)<h_t(j)}) <= 1,
#  A = {d lift: h_t(d) >= h_t(j)}; contributes +w to the dual value): fast exact evaluator of Josepho-type certificates (method: Josepho with ChatGPT,
# github.com/josepho-erdos/erdos-417-totient-bound). Weights are put on the grid w = t*k/10^14 (k integer, rounded DOWN),
# alpha = A/10^14, so every residual is an integer at scale 10^14 (int64). h-comparisons by float with an exact
# integer fallback near ties; final sum exact in Python integers with ceilings at 1e-30.
# Usage: jo_fast.py y D weights.txt NP   (weights.txt as for jo_eval: alpha p/q, then "t j num den")
import sys, time
import numpy as np
from fractions import Fraction
SC = 10**30; Q = 10**14
def cdiv(a, b): return -((-a) // b)
def sieve(n):
    s = np.ones(n + 1, bool); s[:2] = False
    for i in range(2, int(n**.5) + 1):
        if s[i]: s[i*i::i] = False
    return np.flatnonzero(s)
def build(y, D):
    a = {1: 1}; Bsc = 0
    for p in sieve(y).tolist():
        for d, ad in list(a.items()):
            e = 2 if p == 2 else 1
            f = (p - 1) * p ** (e - 1)
            while d * f <= D:
                nd = d * f; c = ad * p ** e
                if c < a.get(nd, 1 << 400): a[nd] = c
                e += 1; f *= p
            Bsc += cdiv(SC * p, (p - 1) * d * f)
    return a, Bsc
def run(y, D, alpha, W, NP, table=None):
    t0 = time.time()
    a, Bsc = table if table else build(y, D)
    keys = np.array(sorted(a), dtype=np.int64); n = len(keys)
    aI = [a[int(k)] for k in keys]; aF = np.array(aI, dtype=np.float64)
    # grid weights
    Wg = []
    for sel in W:
        if len(sel) == 5:
            ra, rb, j, w = sel[1], sel[2], sel[3], sel[4]
            k = (Fraction(w) * Q) // ra       # w' = a k / Q; w' b / a = b k / Q
            if k > 0: Wg.append(('J', ra, rb, j, int(k)))
            continue
        t, j, w = sel
        k = (Fraction(w) * Q) // abs(t)     # w' = |t| k / Q <= w
        if k > 0: Wg.append((t, j, int(k)) if t < 0 else ('J', t, 1, j, int(k)))
    A = int(Fraction(alpha) * Q)            # alpha' = A/Q (rounded down is NOT safe for alpha? any alpha in [0,1] is valid)
    R = np.zeros(n, dtype=np.int64)
    Osum = 0; Cq = 0
    for sel in Wg:
        if sel[0] == 'J':
            _, ra, rb, j, k = sel
            okd = (keys * ra) % rb == 0
            td = np.where(okd, keys * ra // rb, 0)
            idx = np.searchsorted(keys, td); idx[idx >= n] = n - 1
            lift = okd & (keys[idx] == td)
            if j == 0: F = np.ones(n, bool)
            else:
                tj = j * ra // rb
                if (j * ra) % rb or j not in a or tj not in a: raise ValueError((ra, rb, j))
                hj = a[j] / a[tj]
                h = np.where(lift, aF / np.where(lift, aF[idx], 1.0), 0.0)
                F = (~lift) | (keys == j) | (h < hj * (1 - 1e-12))
                near = lift & (np.abs(h - hj) <= hj * 1e-12) & (keys != j)
                for i in np.flatnonzero(near): F[i] = aI[i] * a[tj] < a[j] * aI[int(idx[i])]
            R += (rb * k) * F.astype(np.int64)
            np.subtract.at(R, idx[lift & F], ra * k)
            Cq += rb * k
            continue
        t, j, k = sel
        if t < 0:
            t = -t
            td = keys * t
            idx = np.searchsorted(keys, td); idx[idx >= n] = n - 1
            lift = keys[idx] == td
            if j not in a or t * j not in a: raise ValueError((t, j))
            hj = a[j] / a[t * j]
            h = np.where(lift, aF / np.where(lift, aF[idx], 1.0), 0.0)
            low = lift & (h < hj * (1 - 1e-12))
            near = lift & (np.abs(h - hj) <= hj * 1e-12)
            for i in np.flatnonzero(near): low[i] = aI[i] * a[t * j] < a[j] * aI[int(idx[i])]
            R -= k * (lift & ~low).astype(np.int64)
            np.subtract.at(R, idx[low], t * k)
            Osum += t * k
            continue
        raise AssertionError("unreachable")
        idx = np.searchsorted(keys, td); idx[idx >= n] = n - 1
        lift = keys[idx] == td
        if j == 0: F = np.ones(n, bool)
        else:
            if j not in a or t * j not in a: raise ValueError((t, j))
            hj = a[j] / a[t * j]
            h = np.where(lift, aF / np.where(lift, aF[idx], 1.0), 0.0)
            F = (~lift) | (keys == j) | (h < hj * (1 - 1e-12))
            near = lift & (np.abs(h - hj) <= hj * 1e-12) & (keys != j)
            for i in np.flatnonzero(near): F[i] = aI[i] * a[t * j] < a[j] * aI[int(idx[i])]
        R += k * F.astype(np.int64)
        np.subtract.at(R, idx[lift & F], t * k)
    Ef = (1 - keys / aF) - A / Q + R / Q
    cand = np.flatnonzero(Ef > -1e-9)
    fin = 0; npos = 0
    for i in cand.tolist():
        d = int(keys[i]); ad = aI[i]
        num = (ad - d) * Q - A * ad + int(R[i]) * ad      # E * ad * Q
        if num > 0:
            npos += 1; fin += cdiv(SC * num, ad * Q * d)
    EB = Fraction(Q - A + Cq, Q); assert EB >= 0
    EBsc = cdiv(EB.numerator * Bsc, EB.denominator)
    Asc = cdiv(A * SC, Q) + cdiv(Osum * SC, Q)
    P = sieve(NP); P = P[P > y].tolist()
    Py = sum(cdiv(SC, (p - 1) ** 2) for p in P) + cdiv(SC, NP - 1)
    U = Asc + fin + EBsc + Py
    res = dict(states=n, weights=len(Wg), npos=npos, alpha=A / Q, C=Cq / Q, B=Bsc / SC, fin=fin / SC, EB=EBsc / SC,
               Py=Py / SC, U=U / SC, U_sc=U, ratio=float(Fraction(SC, SC - U)), time=round(time.time() - t0, 1))
    for kk, v in res.items(): print("%-8s %s" % (kk, v), flush=True)
    return res
if __name__ == "__main__":
    y = int(sys.argv[1]); D = int(sys.argv[2]); NP = int(sys.argv[4]) if len(sys.argv) > 4 else 10**5
    L = open(sys.argv[3]).read().split('\n'); alpha = Fraction(L[0].strip()); W = []
    for l in L[1:]:
        if l.strip():
            p = l.split()
            if p[0] == 'J': W.append(('J', int(p[1]), int(p[2]), int(p[3]), Fraction(int(p[4]), int(p[5]))))
            else:
                t, j, wn, wd = map(int, p); W.append((t, j, Fraction(wn, wd)))
    r = run(y, D, alpha, W, NP)
    for c in ["1.187406707", "1.18675", "1.1866", "1.1865", "1.186", "1.1855", "1.185"]:
        print("ratio <", c, ":", Fraction(SC, SC - r["U_sc"]) < Fraction(c))
