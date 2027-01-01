# Bound barrier for state-level proofs, version 2 (corrected). 31 Dec 2026.
This is version 2. Its corrections follow an independent check:
- (i) the world is the D = infinity world W_H(y, inf); the finite-D world violates a C(y) row, and "barrier = max over D" is withdrawn;
- (ii) the scale law (C3) is "<=" in general, with "=" only where qA lies inside the totients.
Labels: PROVED / CERTIFIED (exact integer arithmetic, or floats with an explicit rounding margin where stated) / EVIDENCE / CONJECTURE.

## 1. The proof class C(y)
Fix y. The state map is s(v) = phi(y-smooth part of l(v)), i.e. typ(v) in PointwiseLossProof.lean. A proof with cutoff D_p treats
the states above D_p as one star state. A proof is in C(y) if it bounds limsup V/V' by 1/(1 - U), where U is an upper bound for
E[L(s(v))] (with L(*) := 1) plus a valid rough term. It may use only linear constraints on the joint law of the states of
(v, v/q, v/(q q'), ...) at rational dilations q, of these kinds:
- (C1) Minimality inside the smooth part: a_v = a(d), the least y-smooth preimage of d (a_eq_mS).
- (C2) Alternative-preimage (exchange) comparisons between dilated values: Josepho's (3) with its tie case, in any composition.
- (C3) The scale law, nu(dil q A) <= nu(A)/q, with EQUALITY when qA is a subset of T (always for q = 2^k, since 2T is in T).
  Implemented form: nu_dil, LPWorldProof.lean:259.
- (C4) Upper-bound counts: caps nu(s = d) <= 1/d, the star bound nu(*) <= B(D_p) (Josepho's (6)), union/sieve upper bounds on state
  shares, P_y-type bounds on the rough part, and the relative cap RC (RELCAP.md).
- Also the OR / telescoping rows (OUTSIDE_CY.md sec. 0).
NOT in C(y): inputs about the joint law of the state with the rough part (prime-pattern statistics), and any LOWER bound for counts
of primes in patterns.

## 2. The world W_H(y, inf)
- S = S_y is the set of all values phi(a) with a y-smooth (no truncation). Each state d has its least y-smooth preimage a(d).
- kappa := (sum_{d in S} 1/d)^{-1}. It is positive, since sum_{a y-smooth} 1/phi(a) = prod_p (1 + p/(p-1)^2) < infinity.
- The world assigns v = e phi(b), with state law mu(e) = kappa/e and a rough part b that is independent of the state,
  scale-consistent, merge-free and has rough loss 0. Then l(v) = a(e) b.
- Dilations act on the state only: v/q is a totient with state e/q and the same rough part iff e/q is in S. Otherwise the world
  counts it as non-totient, or (for v q with q c + 1 a prime > y) as a change of the rough part b -> p b, OUTSIDE_CY.md (a).

## 3. Consistency with C(y) [PROVED]
- (C1) a(e) is the least y-smooth preimage by definition.
- (C2) If s(v) = t c with c in S, then s(v/t) = c, with l(v/t) = a(c) b and l(v) = a(tc) b. Josepho's comparison holds with
  equality, and the tie clause "equality forces d = c" is met. Every alternative preimage a(e') b' of a dilated value has
  a(e') >= a(e) by minimality. Compositions are comparisons along the composite dilation, since the state map is deterministic.
- (C3) For a state set A: nu_world(dil q A) = kappa * sum_{c in A, qc in S} 1/(qc) <= nu_world(A)/q, with equality when qc is in S
  for every c in A. For q = 2^k, 2c is in S for every c in S (phi(2a) or phi(4a)), so the equalities that reality has (qA inside T)
  hold in the world. [This is the correction (ii). The finite-D world fails here for c > D/2 (the violated row found by the independent check), which is why
  D = infinity is used.]
- (C4) Caps: kappa <= 1. RC: mu(d) = mu(1)/d with E1 = 0. Rough loss 0 <= any P_y.
  Star row, LEMMA STAR-H [PROVED]: for every D, sum_{d in S, d > D} 1/d <= B(D) * kappa^{-1}, i.e. the world's star mass
  kappa * sum_{d > D} 1/d <= B(D).
  Proof. Take a state d > D and write a(d) by primes in increasing order. Let p be the first prime at which the partial product's
  phi exceeds D. Then a(d) = a'' p^e r, where:
  - a'' uses only primes < p and phi(a'') <= D;
  - e >= e*, the first exponent with phi(a'') phi(p^e) > D;
  - r uses only primes > p.
  By minimality of a(d), a'' is the least (primes < p)-preimage of d'' := phi(a''), so d'' is an entry of jo_eval.build's table at
  stage p. For fixed (d'', p, e), distinct d give distinct values phi(r), and each phi(r) is in S. So
    sum_{d > D} 1/d <= sum_{(d'', p, e >= e*)} 1/(d'' phi(p^e)) * sum_{w in S} 1/w = B(D) / kappa,
  using sum_{e >= e*} 1/phi(p^e) = p/((p - 1) phi(p^{e*})), which is exactly the summand of B in jo_eval.build.
  This is Josepho's (6) argument with "nu(T) <= 1" replaced by "kappa sum_{S} 1/w = 1". QED.
  So the star row holds at EVERY cutoff D_p, with no numerical tail.
  (the independent check's direct test, 10x margin at D_p = 1e3, 1e5, 1e7, agrees. star_row_check.py confirms D_p <= 1e8 numerically.)
- OR / telescoping rows: they use pointwise conditions on allowed triples plus nu_dil equalities at q = 2, 4. The world's triples
  (e, e/2, e/4) are tie-case triples, always allowed, and the q = 2, 4 equalities hold in W_H(y, inf). [PROVED, argument level,
  confirmed by the independent check.]
Soundness: a linear consequence of constraints that all hold in the world also holds in the world. For LP-dual certificates this is
weak duality. Hence every C(y) proof, at any cutoff D_p, has
    U >= E_world[proof's loss] >= kappa * (sum_{d <= D_p} L(d)/d + sum_{d > D_p} 1/d) >= alpha_H(y, inf) := kappa * sum_{d in S} L(d)/d.

## 4. THEOREM (barrier, v2) [PROVED + CERTIFIED]
No proof in C(y) gives limsup V/V' < 1/(1 - alpha_H(y, inf)). Certified lower bounds (barrier_values.py: exact floors/ceilings at scale
1e30 for d <= D; tail Zt <= B Z_D/(1 - B) from Lemma STAR-H; 0 <= L <= 1):

| y | exact up to D | states | B(D) | tail Zt <= | alpha_H(y, inf) in | barrier >= |
|---|---|---|---|---|---|---|
| 257 | 1e10 | 764,878 | 1.584e-4 | 5.99e-4 | [0.1369857523, 0.1371659219] | **1.1587294** |
| 509 | 1e10 | 2,145,304 | 4.839e-4 | 1.94e-3 | [0.1337437425, 0.1342926451] | **1.1543928** |
| 1021 | 1e10 | 4,732,411 | 1.382e-3 | 5.80e-3 | [0.1308759646, 0.1324408789] | **1.1505838** |
| 2053 | 1e9 | 2,653,881 | 9.380e-3 | 4.13e-2 | [0.1273633144, 0.1380385050] | **1.1459523** |

(y = 1021 at D = 1e9 gives a weaker lower bound, 1.1501056: barrier_y1021.log.)
Compared with v1: at y = 257 the barrier is 1.1587294 (v1: 1.158764835, a finite-D value). Larger y gives weaker certified lower
bounds here, because the exact part is shorter (D = 1e9 at y = 2053). The point estimates (D = 1e8 midpoints) are 1.1545 / 1.1509 / 1.1476.
Our certified 1.182926 (y = 257) is 0.0242 above the y = 257 barrier.

## 5. Reading [unchanged from v1, with the corrections]
- The barrier is per y, and it falls with y. alpha_H(y) decreases (about 0.137, 0.134, 0.131, 0.129 for y = 257 ... 2053), so there
  is no y-uniform barrier near 1.18.
- OUTSIDE_CY.md (b): as y -> infinity, W_H is OAI's merge-free coefficient. So C(y) proofs are not barred from the 1.13-1.14 range in
  principle. CONJECTURE that alpha_H(inf) equals the merge-free loss.
- Between the barrier and our bound at y = 257: the one-scale LP ceiling is ~0.1542 (float). Depth-2 joint lifts close about 10% of
  that gap (truncated worlds), and RC is worth about 0.0006 in U at full scale (RELCAP.md). The rest needs merge information
  (lower bounds on prime patterns), which is parity-blocked (OUTSIDE_CY.md (a), (d)).
- The "max over D" remark of v1 is WITHDRAWN. alpha_H(y, D) is not flat in D (0.1464 at D = 8, 0.1383 at D = 1e3, 0.13702 at D = 1e7;
  the independent check). Only the D = infinity value is a barrier for C(y).

Scripts: barrier_values.py (this table), star_row_check.py (numerical star check), harm_tail2.py (an older, weaker Rankin-DFS tail,
superseded by Lemma STAR-H), jo_harm_cert.py (v1).
