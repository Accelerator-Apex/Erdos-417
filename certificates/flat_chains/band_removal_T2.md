# Lemma T2 (band removal on the TRANSLATED simplex) and Step 7 (remaining facets). Written as proofs. 31 Dec 2026.
Sources:
- C_phase/oai_clean.txt sec 3.3: the simplex S_j(kappa), Lemma 3.4 (slack inversion, unit Jacobian), Lemma 3.5 (concentration),
  (3.5) = Ford's Lemma 3.7.
- Project notes on the flat chains, sections 20.1, 27.1 to 27.3 and 28.5.
Labels: PROVED / PROVED-modulo-READING (an OAI statement used as I read it) / GAP.

## Part 1. Lemma T2

### Setting (OAI sec 3.3 notation)
- u_0 = B, and u_i = log_2 p_i (1 <= i <= j), with the primes decreasing.
- The prefix simplex is S_j(1) = {s_i := u_i - sum_{r=i+1}^{j} a_{r-i} u_r >= 0, 0 <= i <= j}.
- Inversion (Lemma 3.4): u_i = sum_{t=i}^{j} g_{t-i} s_t and B = sum_{t=0}^{j} g_t s_t. The map u -> s has determinant 1,
  g_0 = 1, g_t > 0.
- Under uniform measure, W_t = g_t s_t / B is uniform on the standard simplex (Dirichlet).
- Lemma 3.5 (OAI): for h_i >= C_eta (Q + 1), j = m - Q, Pr(|u_i/b_i - 1| > eta) <= C_eta e^{-c_eta h_i}.

### Translated simplex
- Fix a bottom configuration: tail coordinates u_r (j < r <= j + K) with 0 <= u_r <= T0.
- In the witness inequalities ((2.5)/(3.10)) each prefix slack acquires the fixed shift
  beta_i := sum_{r=j+1}^{j+K} a_{r-i} u_r >= 0 (0 <= i <= j).
- The translated region is S_j^beta := {s_i(u) >= beta_i, 0 <= i <= j}, with uniform volume measure on (u_1, ..., u_j).
- Write psi_i := sum_{t=i}^{j} g_{t-i} beta_t and psi := psi_0 = sum_t g_t beta_t.

### LEMMA T2(a) (exact reduction) [PROVED]
If psi < B, then in law on S_j^beta:
   u_i = (1 - psi/B) u~_i + psi_i   for all i,
where (u~_1, ..., u~_j) has the uniform law of S_j(1) (same B). Consequently
   |u_i/b_i - 1| <= |u~_i/b_i - 1| + psi/B + psi_i/b_i.        (T2.1)

Proof.
1. Put sigma_i := s_i(u) - beta_i. The map u -> sigma is u -> s followed by a constant translation, so it is affine with unit
   Jacobian.
2. By the inversion identity applied to s = sigma + beta: u_i = sum_{t>=i} g_{t-i} sigma_t + psi_i, and
   B = sum_t g_t sigma_t + psi.
3. So S_j^beta corresponds exactly to {sigma >= 0, sum_t g_t sigma_t = B - psi}. Uniform measure on u is uniform measure on
   (sigma_1, ..., sigma_j) there (unit Jacobian), with sigma_0 determined by the last equation, since g_0 = 1.
4. Let sigma~ := (B/(B - psi)) sigma. Linear scaling maps the uniform law to the uniform law, so sigma~ is uniform on
   {sigma~ >= 0, sum g_t sigma~_t = B}, i.e. distributed as the slacks of S_j(1).
5. With u~_i := sum_{t>=i} g_{t-i} sigma~_t we get u_i = (1 - psi/B) u~_i + psi_i.
6. Then u_i/b_i - 1 = (1 - psi/B)(u~_i/b_i - 1) - psi/B + psi_i/b_i, and 0 <= psi/B < 1 gives (T2.1). QED.

### LEMMA T2(b) (band removal) [PROVED, given T2(a) and OAI Lemma 3.5]
If h_i >= C_{eta/2}(Q + 1) and psi/B + psi_i/b_i <= eta/2, then the uniform measure on S_j^beta satisfies
   Pr(|u_i/b_i - 1| > eta) <= C_{eta/2} e^{-c_{eta/2} h_i}.
Proof: by (T2.1), the event forces |u~_i/b_i - 1| > eta/2. Apply Lemma 3.5 to u~ with eta/2. QED.

### LEMMA T2(c) (the size of the shift) [PROVED, except the b_i lower bound]
Assume the renewal bound g_n <= G rho^{-n} (OAI (3.5), Ford's Lemma 3.7; G an absolute constant). Assume also
   b_i >= c_b B rho^i h_i/(m + 1)   for h_i >= C(Q + 1)   (*)
Define the normalised bottom size
   Psi := ((m + 1)/(B rho^j)) sum_{t=0}^{j} rho^{j-t} beta_t.
Then:
   psi/B <= G Psi/(m + 1),   psi_i/b_i <= (G/c_b) Psi/h_i,   so psi/B + psi_i/b_i <= (G + G/c_b) Psi/h_i.
Hence T2(b) applies as soon as
   h_i >= max(C_{eta/2}(Q + 1), 2(G + G/c_b) Psi/eta).
The constants depend on the bottom only through a bound Psi <= Psi0.
Explicitly:
- sum_t rho^{j-t} beta_t = sum_{r>j} u_r rho^{j-r} sum_{n=r-j}^{r} a_n rho^n <= sum_{k=1}^{K} u_{j+k} A_k, where
  A_k := rho^{-k} T_k, T_k = sum_{n>=k} a_n rho^n, and A_k <= (2 + ln k)/(1 - rho)^2 (using a_n <= ln(n+1)).
- So Psi <= ((m + 1)/(B rho^j)) T0 sum_{k<=K} A_k <= T0 K (2 + ln K)(m + 1) / ((1 - rho)^2 B rho^j).
Proof.
1. psi_i = sum_{t=i}^{j} g_{t-i} beta_t <= G rho^i sum_{t>=i} rho^{-t} beta_t <= G rho^{i-j} sum_t rho^{j-t} beta_t
   = G rho^i Psi B/(m + 1).
2. Divide by b_i using (*). This gives psi_i/b_i <= (G/c_b) Psi/h_i.
3. The case i = 0 gives psi/B <= G Psi/(m + 1) <= G Psi/h_i, since h_i <= m + 1.
4. The closed form for sum_t rho^{j-t} beta_t is the swap of the double sum (n = r - t), and the A_k bound is elementary. QED.

### Reading of the size condition
- (m + 1)/(B rho^j) is the reciprocal of the nominal scale of the LAST prefix coordinate: b_j ~ B rho^j/(m + 1), by (*) and the
  W-representation.
- So Psi ~ T0 K ln K / b_j. A bottom of size O(b_j), the natural continuation of the chain, has Psi = O(K ln K). The extra
  condition h_i >~ Psi/eta then has the same shape as OAI's own h_i >= C_eta(Q + 1).
- No rate in x or H is needed: everything is uniform once Psi <= Psi0 (comparison R1).

### Flags
- (*) is not stated in OAI as text. The extracted Lemma 3.5 reads "|u_i/b_i - 1|"; (3.10) uses e^{b_i} for the band, so the symbol
  is garbled in the text dump.
- I derived (*) from OAI's proof representation u_i/(B rho^i) = sum_{t>=i}(1 + O(rho^{t-i})) W_t, whose concentration point is
  (j - i + 1)/(j + 1)(1 + O((Q + 1)/h_i)).
- Status: PROVED-modulo-READING of b_i. If b_i is instead the band centre e^{b_i} of (3.10), replace b_i by that centre: T2(a),
  T2(b) are unchanged, and T2(c) needs the analogous lower bound.
- Verdict, Lemma T2: (a) and (b) PROVED; (c) PROVED modulo (*) (a reading of OAI's b_i, plus (3.5) as cited).

## Part 2. Step 7, remaining facets

### Setting (NOTES sec 21, 27, 28.5)
- Bottom v_0 fixed. Free levels with positions v_1 <= ... <= v_k, and v_1 >= max(v_0, UC).
- Weight e^{-u sum_l c_l v_l}. Pattern facets t_l = v_l - sum_i a_i v_{l-i} < 0 (l in [7, k-4] and k).
- Prime measure on a coordinate: mu(dv) = dv + dDelta(v). D(v) := Delta([v, infinity)) is the cumulative discrepancy, with
  |D(v)| <= K_D e^{-2v} for v >= UC (Dusart-type: |D| <= 0.2 e^{-2v} for large v and bounded below, so K_D < infinity;
  K_D is not computed here).

### Step 7(i): coordinates at positions >> 10 [PROVED, crude mass bound suffices]
- Replacing the measure of a coordinate whose admissible positions are >= V changes the class profile by at most
  int_{v>=V} |dDelta| x sup(kernel) <= C K_D e^{-2V} x (class mass), up to the class-mass normalisation.
- At the Gaussian bulk the free coordinates above level 1 sit at positions ~1/(u C_j) >= ~840 (k = 22, sec 26.5), so this is
  <= e^{-1600}. This is far below d_crit at any phase. No phase sharing is needed for them. PROVED (given K_D).

### Step 7(ii): the first free level, cut facet [PROVED, sec 27.3]
E_T(u) = int e^{-u C_1 x} dDelta = u C_1 int e^{-u C_1 x} D(x) dx. Expanding e^{-u C_1 x} gives
   E_T(u) = sum_n (-1)^n C_1^{n+1} u^{n+1} M_n/n!,   with |M_n| = |int x^n D| <= K_D e^{-2 UC} n!/2^n.
The series has radius 2/C_1 ~ 7e4 (k = 22) in u, which contains the whole Gaussian-relevant range u <= 2.5e3 (y >= -11). The
remaining range y < -11 carries F-mass < e^{-33} of the class. By sec 27.1 phase sharing, each u^n term is invisible. Uniform
convergence holds on u <= u* < 2/C_1 (geometric majorant (C_1 u/2)^n). PROVED.

### Step 7(iii): the first free level with the ordering and pattern facets [GAP for the sharp form; PROVED crude form for k >= 24]
- Exactly, with the other free coordinates Lebesgue,
  E_T(u) = (main factors) x int dDelta(w) e^{-u C_1 w} P(u, w).
  P is the conditional pattern probability. By homogeneity it is a function of (u w, u v_0). As shown in VERIFY_FR2 item 3,
  P = Pr(S* > s) is a survival function, monotone, with values in [P_inf, 1].
- The form "u^{-(m-1)} int dDelta e^{-u C_j x} phi(u x)" of sec 28.5 holds only in the homogeneous cone (v_0 = 0, no cut). With
  v_0 and UC fixed, phi depends on (u x, u v_0, u UC). The u-series route needs phi to be entire with exponential type tau, and
  needs u tau < 2 on the relevant range.
- By Brion's formula, phi is an exponential polynomial sum_v P_v(s) e^{-s c_v} over the vertices of the cone section. But those
  vertices include WALL-TIGHT configurations (t_l = 0, a face of the pattern region). For them c_v = <c, v> = O(gamma v_0) = O(1),
  not O(C_j).
- So the exponential type is O(1), the series converges only for u <~ 1, and the sharp (phase-sharing) form is NOT established.
  This is the gap. Sec 28.5's "routine" is not routine.
- What IS proved: split P = 1 - (1 - P).
  - The P = 1 part is the cut-facet form 7(ii): invisible.
  - The rest is a nonnegative perturbation of mass <= (1 - P_inf) x (crude transfer mass). The crude mass is
    1.9e-6 (k = 22), i.e. sec 27.3's estimate with <u> = 5.70. It scales with C_1 (2.9e-5, 9.7e-6, 3.2e-6 at k = 22, 24, 26),
    a factor of about 3 per two levels.
  - With 1 - P_inf <= 0.07 (cone_share MC: P_free >= 0.93 at every x; EVIDENCE) the deviation is <= 1.3e-7 (k = 22),
    7.5e-8 (k = 23), 4.4e-8 (k = 24), 1.5e-8 (k = 26).
  - Against d_crit = 8.1e-8 (I8 convention, tail-fixed; VERIFY_I8TAIL item 4) it passes for k >= 23 (marginal), and comfortably
    for k >= 24. It fails at k = 22 by 1.6x.
  - Inputs: K_D explicit (not computed), and P_inf (MC, EVIDENCE).
- Products over several replaced coordinates: each extra coordinate is of type 7(i) (positions >> 10). It contributes a factor
  (1 + O(e^{-2V})), handled by the crude bound. PROVED given 7(i).
- Verdict, Step 7: cut facet and high coordinates PROVED. The ordering/pattern facets on the first free level are a GAP in the sharp
  form. A crude form is PROVED for k >= 24 (k = 23 marginal, k = 22 fails), modulo an explicit K_D and a certified P_inf.

## Summary of verdicts
1. Lemma T2: PROVED (a, b). (c) PROVED modulo the reading of OAI's b_i (its lower bound (*)) and the cited (3.5).
2. Step 7:
   - PROVED for the cut facet and for every coordinate at positions >> 10;
   - GAP for the ordering/pattern facets on the first free level (exponential type O(1) from wall-tight vertices);
   - crude closure PROVED for k >= 24 (needs explicit K_D and a certified P_inf >= 0.93).
