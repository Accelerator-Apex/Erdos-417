import Erdos417.BoundCertW_ChkGrpN

/-!
# Full per-row check with the coverage built inside the check (helper EV-9D9, round 6, 26 Dec 2026)

Core Lean only. Rows come in whole odd-part lists `h, …` (members `d = h · 2^v`, `v` nondecreasing).
Nothing about the coverage is stored per row for a pessimistic (P) row:
* `lu`, `tu` are recomputed as `⌈SC (a − d)/a⌉`, `⌈SC (a₂ − 2d)/a₂⌉`;
* key caps: claims `(i, j)` into the 22-key table `KL` (`KL[i] = (k, K)`), counted only if `k · 2^j = d`
  (dropping caps is always safe);
* χ primes: the table `CL` of `(o, e, C_p)` with `p − 1 = o · 2^e`, `o` odd; the list keeps those with
  `o ∣ h`, a member keeps those with `e ≤ v` (complete: `(p − 1) ∣ h 2^v` iff `o ∣ h ∧ e ≤ v`);
* pull-back minus: the table `TT` of `(h_t, v_t, X_t)` (`t = h_t 2^{v_t}`), member keeps `h_t = h ∧ v_t = v`;
* patches: member `pt` (a cap at key `d`); the run of member `i` is the prefix sum `∑_{k ≤ i} pt_k`;
* the header (bucket, ML, envelope index, folded constants, threshold `TN/TD`) is looked up in a
  verified global tree `HT` (every leaf verified, so any index gives a verified header);
* ML of a P row: `0`, or `h = 1` and `ML ≤ v` (power-of-two type);
* bucket threshold: `(a − d) · TD ≤ TN · a` (the `hbk` fact `1 − d/a ≤ thr_bk`).
An X row (one of the 825 exact types) carries its static coverage as `x = cov_static + OFF` and its ML is
the header's (both stay hypotheses on the Mathlib side: exact `m_S` facts).
-/

namespace Erdos417Chk.V3
open Erdos417Chk Erdos417Chk.V2

structure Hdr where
  bk : Nat
  ML : Nat
  idx : Nat
  KPn : Nat
  KSn : Nat
  KP0n : Nat
  KS0n : Nat
  TN : Nat
  TD : Nat

inductive HT where
  | lf (h : Hdr)
  | nd (l r : HT)

def HT.get : HT → Nat → Hdr
  | .lf h, _ => h
  | .nd l r, i => if i % 2 = 0 then l.get (i / 2) else r.get (i / 2)

def HT.allOk (p : Hdr → Bool) : HT → Bool
  | .lf h => p h
  | .nd l r => l.allOk p && r.allOk p

theorem HT.get_ok {p : Hdr → Bool} : ∀ (t : HT) (i : Nat), t.allOk p = true → p (t.get i) = true
  | .lf h, _, H => H
  | .nd l r, i, H => by
    simp only [HT.allOk, Bool.and_eq_true] at H
    simp only [HT.get]
    split
    · exact HT.get_ok l _ H.1
    · exact HT.get_ok r _ H.2

def hdrOk (J nE OFF : Nat) (lamZ : Nat → Int) (betaZ : Nat → Nat → Int) (PRE SUF : Nat → Nat → Int)
    (H : Hdr) : Bool :=
  grpOk J nE lamZ betaZ PRE SUF H.bk H.ML H.idx ((H.KPn : Int) - 2 * OFF) ((H.KSn : Int) - 2 * OFF)
    ((H.KP0n : Int) - 2 * OFF) ((H.KS0n : Int) - 2 * OFF)

structure Mem where
  v : Nat
  a : Nat
  a2 : Nat
  g : Nat
  pt : Nat
  x : Nat
  ks : List (Nat × Nat)

/-- short forms for the chunk files: plain P row, P row with a patch -/
def mp (v a a2 g : Nat) : Mem := ⟨v, a, a2, g, 0, 0, []⟩
def mq (v a a2 g pt : Nat) : Mem := ⟨v, a, a2, g, pt, 0, []⟩

structure Lst where
  h : Nat
  ms : List Mem

def keySum (KL : List (Nat × Nat)) (d : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, j) :: t => (if (KL.getD i (0, 0)).1 * 2 ^ j = d then (KL.getD i (0, 0)).2 else 0) + keySum KL d t

def chiSum (v : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (e, c) :: t => (if e ≤ v then c else 0) + chiSum v t

def tSum (v : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (w, c) :: t => (if w = v then c else 0) + tSum v t

def chiOf (h : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (o, e, c) :: t => if h % o = 0 then (e, c) :: chiOf h t else chiOf h t

def tOf (h : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (ht, vt, c) :: t => if ht = h then (vt, c) :: tOf h t else tOf h t

/-- positive part of the coverage (shifted by `OFF`), run included -/
def posOf (OFF : Nat) (KL : List (Nat × Nat)) (h run : Nat) (m : Mem) : Nat :=
  (if m.x = 0 then OFF + keySum KL (h * 2 ^ m.v) m.ks else m.x) + run

/-- negative part of the coverage (χ primes and pull-back minus), `0` for X rows -/
def negOf (chiL tL : List (Nat × Nat)) (m : Mem) : Nat :=
  if m.x = 0 then chiSum m.v chiL + tSum m.v tL else 0

def luOf (SC d a : Nat) : Nat := (SC * (a - d) + a - 1) / a
def tuOf (SC d a2 : Nat) : Nat := (SC * (a2 - 2 * d) + a2 - 1) / a2

def memOk (SC OFF : Nat) (H : Hdr) (KL : List (Nat × Nat)) (chiL tL : List (Nat × Nat)) (h run : Nat)
    (m : Mem) : Bool :=
  decide (negOf chiL tL m ≤ posOf OFF KL h run m) &&
  rowGN SC H.ML H.KPn H.KSn H.KP0n H.KS0n (h * 2 ^ m.v) m.a m.a2 (luOf SC (h * 2 ^ m.v) m.a)
    (tuOf SC (h * 2 ^ m.v) m.a2) (posOf OFF KL h run m - negOf chiL tL m) &&
  decide (m.a * H.TD ≤ H.TN * m.a + h * 2 ^ m.v * H.TD) &&
  (decide (m.x ≠ 0) || decide (H.ML = 0) || (decide (h = 1) && decide (H.ML ≤ m.v)))

def memsOk (SC OFF : Nat) (T : HT) (KL : List (Nat × Nat)) (chiL tL : List (Nat × Nat)) (h : Nat) :
    Nat → Nat → List Mem → Bool
  | _, _, [] => true
  | run, vmin, m :: ms => decide (vmin ≤ m.v) &&
      memOk SC OFF (T.get m.g) KL chiL tL h (run + m.pt) m &&
      memsOk SC OFF T KL chiL tL h (run + m.pt) m.v ms

def memsCost (h : Nat) : List Mem → Nat
  | [] => 0
  | m :: ms => (m.pt + h * 2 ^ m.v - 1) / (h * 2 ^ m.v) + memsCost h ms

def lstsOk (SC OFF : Nat) (T : HT) (KL : List (Nat × Nat)) (CL TT : List (Nat × Nat × Nat)) :
    List Lst → Bool
  | [] => true
  | L :: Ls => (decide (L.h % 2 = 1) &&
      memsOk SC OFF T KL (chiOf L.h CL) (tOf L.h TT) L.h 0 0 L.ms) && lstsOk SC OFF T KL CL TT Ls

def lstsCost : List Lst → Nat
  | [] => 0
  | L :: Ls => memsCost L.h L.ms + lstsCost Ls

/-- the chunk check: every list passes and the patch cost is at most `cost` -/
def chunkOk (SC OFF : Nat) (T : HT) (KL : List (Nat × Nat)) (CL TT : List (Nat × Nat × Nat))
    (Ls : List Lst) (cost : Nat) : Bool :=
  lstsOk SC OFF T KL CL TT Ls && decide (lstsCost Ls ≤ cost)

/-! ## Soundness (structural) -/

def runAt (ms : List Mem) (i : Nat) : Nat := ((ms.take (i + 1)).map Mem.pt).sum

theorem memsOk_get {SC OFF : Nat} {T : HT} {KL : List (Nat × Nat)} {chiL tL : List (Nat × Nat)}
    {h : Nat} : ∀ (ms : List Mem) (run vmin : Nat),
    memsOk SC OFF T KL chiL tL h run vmin ms = true → ∀ (i : Nat) (hi : i < ms.length),
      memOk SC OFF (T.get ms[i].g) KL chiL tL h (run + runAt ms i) ms[i] = true ∧
      vmin ≤ ms[i].v ∧ ∀ k (hk : k ≤ i), vmin ≤ (ms[k]'(by omega)).v ∧ (ms[k]'(by omega)).v ≤ ms[i].v
  | [], _, _, _, i, hi => by simp at hi
  | m :: ms, run, vmin, H, i, hi => by
    simp only [memsOk, Bool.and_eq_true, decide_eq_true_eq] at H
    obtain ⟨⟨hv, hm⟩, hr⟩ := H
    cases i with
    | zero =>
      refine ⟨?_, hv, fun k hk => ?_⟩
      · simpa [runAt] using hm
      · have : k = 0 := by omega
        subst this; exact ⟨hv, Nat.le_refl _⟩
    | succ i =>
      have hi' : i < ms.length := by simp at hi; omega
      obtain ⟨h1, h2, h3⟩ := memsOk_get ms (run + m.pt) m.v hr i hi'
      refine ⟨?_, Nat.le_trans hv h2, fun k hk => ?_⟩
      · have e : run + runAt (m :: ms) (i + 1) = run + m.pt + runAt ms i := by
          simp [runAt, List.take_succ_cons, List.map_cons, List.sum_cons]; omega
        simpa [e] using h1
      · cases k with
        | zero => exact ⟨hv, by simpa using h2⟩
        | succ k =>
          obtain ⟨a1, a2⟩ := h3 k (by omega)
          exact ⟨Nat.le_trans hv a1, by simpa using a2⟩

theorem lstsOk_get {SC OFF : Nat} {T : HT} {KL : List (Nat × Nat)} {CL TT : List (Nat × Nat × Nat)} :
    ∀ (Ls : List Lst), lstsOk SC OFF T KL CL TT Ls = true → ∀ L ∈ Ls,
      L.h % 2 = 1 ∧ memsOk SC OFF T KL (chiOf L.h CL) (tOf L.h TT) L.h 0 0 L.ms = true
  | [], _, L, hL => by simp at hL
  | L' :: Ls, H, L, hL => by
    simp only [lstsOk, Bool.and_eq_true, decide_eq_true_eq] at H
    rcases List.mem_cons.mp hL with e | e
    · subst e; exact H.1
    · exact lstsOk_get Ls H.2 L e

/-- **per-member facts of a passing chunk**: the header is a verified one, the row passes the
grouped Nat check with `cov = pos − neg − OFF`, the run is the patch prefix sum, `v` is nondecreasing,
the bucket threshold holds, and a P row has `ML = 0` or is a power of two with `ML ≤ v`. -/
theorem chunk_mem {SC OFF J nE : Nat} {lamZ : Nat → Int} {betaZ : Nat → Nat → Int}
    {PRE SUF : Nat → Nat → Int} {T : HT} {KL : List (Nat × Nat)} {CL TT : List (Nat × Nat × Nat)}
    {Ls : List Lst} {cost : Nat}
    (hT : T.allOk (hdrOk J nE OFF lamZ betaZ PRE SUF) = true)
    (hC : chunkOk SC OFF T KL CL TT Ls cost = true) (L : Lst) (hL : L ∈ Ls) (i : Nat)
    (hi : i < L.ms.length) :
    let m := L.ms[i]
    let H := T.get m.g
    let d := L.h * 2 ^ m.v
    let pos := posOf OFF KL L.h (runAt L.ms i) m
    let neg := negOf (chiOf L.h CL) (tOf L.h TT) m
    L.h % 2 = 1 ∧ neg ≤ pos ∧
    V2.typeRowOkE SC J nE lamZ betaZ PRE SUF d m.a m.a2 H.bk H.ML H.idx (luOf SC d m.a : Int)
      (tuOf SC d m.a2 : Int) (((pos - neg : Nat) : Int) - OFF) = true ∧
    m.a * H.TD ≤ H.TN * m.a + d * H.TD ∧
    (m.x ≠ 0 ∨ H.ML = 0 ∨ (L.h = 1 ∧ H.ML ≤ m.v)) ∧
    (∀ k (hk : k ≤ i), (L.ms[k]'(by omega)).v ≤ m.v) ∧
    lstsCost Ls ≤ cost := by
  simp only [chunkOk, Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨hodd, hms⟩ := lstsOk_get Ls hC.1 L hL
  obtain ⟨hm, -, hk⟩ := memsOk_get L.ms 0 0 hms i hi
  rw [Nat.zero_add] at hm
  have hH := HT.get_ok T (L.ms[i]).g hT
  simp only [memOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hm
  obtain ⟨⟨⟨hneg, hrow⟩, hthr⟩, hml⟩ := hm
  refine ⟨hodd, hneg, typeRowOkE_of_grpN (SC := SC) (J := J) (nE := nE) (OFF := OFF) (lamZ := lamZ) (betaZ := betaZ) (PRE := PRE) (SUF := SUF) (by simpa only [hdrOk] using hH) hrow, hthr, ?_, fun k hk' => (hk k hk').2, hC.2⟩
  rcases hml with (h1 | h1) | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨h1, h2⟩)

end Erdos417Chk.V3

#print axioms Erdos417Chk.V3.chunk_mem
