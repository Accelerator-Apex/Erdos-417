# exact evaluator of Josepho-type certificates (any y, D, alpha, weights). Method of Josepho's WRITEUP sec. 4-6
# (Josepho with ChatGPT, github.com/josepho-erdos/erdos-417-totient-bound); own code. Usage:
#   jo_eval.py y D weights.txt      (weights.txt: first line alpha as p/q; then lines "t j wnum wden")
# Prints exact upper bounds (ceil at 1e-30) and 1/(1-U). Library use: evaluate(y, D, alpha, W, table=None).
import sys, time
from fractions import Fraction
from math import lcm
SC = 10**30
def cdiv(a, b): return -((-a) // b)
def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n**.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
def build(y, D):
    a = {1: 1}; Bsc = 0
    for p in primes_upto(y):
        old = list(a.items())
        for d, ad in old:
            e = 2 if p == 2 else 1
            f = (p - 1) * p ** (e - 1)
            while d * f <= D:
                nd = d * f; cand = ad * p ** e
                if cand < a.get(nd, 1 << 400): a[nd] = cand
                e += 1; f *= p
            Bsc += cdiv(SC * p, (p - 1) * d * f)
    return a, Bsc
def Py_sc(y, N=10**5):
    s = 0
    for p in primes_upto(N):
        if p > y: s += cdiv(SC, (p - 1) ** 2)
    return s + cdiv(SC, N - 1)
def evaluate(y, D, alpha, W, table=None, verbose=True, NP=10**5):
    a, Bsc = table if table else build(y, D)
    C = sum(Fraction(w) / t for t, j, w in W if t > 0)
    Om = sum(Fraction(w) for t, j, w in W if t < 0)
    LT = 1
    for t, j, w in W: LT = lcm(LT, (Fraction(w) / abs(t)).denominator, Fraction(w).denominator)
    DEN = LT
    res = {}
    for t, j, w in W:
        w = Fraction(w)
        if w == 0: continue
        if j != 0 and not (j in a and abs(t) * j in a): raise ValueError(("bad j", t, j))
        if t < 0:
            tt = -t; up = int(w / tt * DEN); dn = int(w * DEN)
            assert Fraction(up, DEN) == w / tt and Fraction(dn, DEN) == w
            aj = a[j]; atj = a[tt * j]
            for d, ad in a.items():
                atd = a.get(tt * d)
                if atd is None: continue
                if ad * atj < aj * atd: res[tt * d] = res.get(tt * d, 0) - dn     # c = d in the low set: t*d in Pull_low
                else: res[d] = res.get(d, 0) - up                                  # d in A
            continue
        up = int(w / t * DEN); dn = int(w * DEN)
        assert Fraction(up, DEN) == w / t and Fraction(dn, DEN) == w
        aj = a.get(j); atj = a.get(t * j)
        for d, ad in a.items():
            td = t * d
            atd = a.get(td)
            if j == 0 or atd is None or d == j or ad * atj < aj * atd:
                res[d] = res.get(d, 0) + up
                if atd is not None: res[td] = res.get(td, 0) - dn
    an, ad_ = alpha.numerator, alpha.denominator
    fin = 0; npos = 0
    for d, ad in a.items():
        num = (ad - d) * ad_ * DEN - an * ad * DEN + res.get(d, 0) * ad * ad_
        if num > 0:
            npos += 1; fin += cdiv(SC * num, ad * ad_ * DEN * d)
    EB = 1 - alpha + C
    assert EB >= 0
    EBsc = cdiv(EB.numerator * Bsc, EB.denominator)
    Asc = cdiv(alpha.numerator * SC, alpha.denominator) + cdiv(Om.numerator * SC, Om.denominator)
    Py = Py_sc(y, NP)
    U = Asc + fin + EBsc + Py
    out = dict(states=len(a), npos=npos, C=float(C), B=Bsc / SC, fin=fin / SC, EB=EBsc / SC, Py=Py / SC, U=U / SC,
               Uexact_sc=U, ratio=float(Fraction(SC, SC - U)))
    if verbose:
        for k, v in out.items(): print("%-10s %s" % (k, v))
    return out
if __name__ == "__main__":
    y = int(sys.argv[1]); D = int(sys.argv[2])
    L = open(sys.argv[3]).read().split('\n')
    alpha = Fraction(L[0].strip())
    W = []
    for l in L[1:]:
        if l.strip():
            t, j, wn, wd = map(int, l.split()); W.append((t, j, Fraction(wn, wd)))
    NP = int(sys.argv[4]) if len(sys.argv) > 4 else 10**5
    t0 = time.time(); evaluate(y, D, alpha, W, NP=NP); print("time %.1f" % (time.time() - t0))
