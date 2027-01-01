import Erdos417.PointwiseLossProof

/-!
# Josepho's comparison of least preimages (Erdős #417, the 19/16 bound)

Argument by **Josepho** (mathematics, code and draft by ChatGPT, OpenAI GPT-6 in Codex), public draft
`github.com/josepho-erdos/erdos-417-totient-bound` (WRITEUP.md §3–4, 30 Dec 2026). Formalised by K-2SO.

For a set `S` of primes, `typ S v = φ(S-part of ℓ(v))` and `mS S d` is the least `S`-composed preimage of
`d` (`PointwiseLossProof.lean`). For a finite state set `St` and integers `t, j`, the **selector** is
`Fsel t j d :⇔ j = 0 ∨ t·d ∉ St ∨ d = j ∨ mS(d)·mS(t·j) < mS(j)·mS(t·d)`
(the last clause is `h_t(d) < h_t(j)` with `h_t(c) = mS(c)/mS(t·c)`, cross-multiplied).

PROVED:
* `jo_compare` (WRITEUP (3)): if `typ v = t·c`, `u = v/t`, `typ u = d` and `c, t·d` are `S`-totients, then
  `mS(d)·mS(t·c) ≤ mS(c)·mS(t·d)`; and equality forces `d = c`.
* `jo_project` (WRITEUP (4), pointwise): if `typ v = t·c` with `c, t·c ∈ St` and `Fsel t j c`, then `t ∣ v`,
  `v/t` is a totient, and either `typ (v/t) ∉ St` or `Fsel t j (typ (v/t))`.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Erdos417.BC
open scoped Classical

/-- `d` has an `S`-composed preimage. -/
def SPre (S : Set ℕ) (d : ℕ) : Prop := ∃ n, 0 < n ∧ PrimesIn S n ∧ n.totient = d

/-- Josepho's selector `F_{t,j}` on states (WRITEUP §4). -/
def Fsel (S : Set ℕ) (St : Finset ℕ) (t j d : ℕ) : Prop :=
  j = 0 ∨ t * d ∉ St ∨ d = j ∨ mS S d * mS S (t * j) < mS S j * mS S (t * d)

lemma typ_SPre (S : Set ℕ) {v : ℕ} (hv : IsTotient v) : SPre S (typ S v) := by
  have hn := (ell_spec hv).1.1
  obtain ⟨-, ha, -⟩ := split_spec S hn
  exact ⟨_, (pos_parts S hv).1, ha, rfl⟩

lemma ell_eq_parts (S : Set ℕ) {v : ℕ} (hv : IsTotient v) :
    ell v = mS S (typ S v) * bPart S (ell v) := by
  rw [← a_eq_mS S hv]; exact (split_spec S (ell_spec hv).1.1).1.symm

/-- `v = t·c·φ(b_v)` when `typ v = t·c`. -/
lemma v_eq_typ (S : Set ℕ) {v : ℕ} (hv : IsTotient v) :
    v = typ S v * (bPart S (ell v)).totient := v_eq_parts S hv

/-- **Josepho's comparison lemma (3)**, cross-multiplied, with its tie case. -/
theorem jo_compare (S : Set ℕ) {v t c : ℕ} (hv : IsTotient v) (ht : 0 < t)
    (hc : SPre S c) (htc : typ S v = t * c) (hu : IsTotient (v / t))
    (htd : SPre S (t * typ S (v / t))) :
    mS S (typ S (v / t)) * mS S (t * c) ≤ mS S c * mS S (t * typ S (v / t)) ∧
      (mS S (typ S (v / t)) * mS S (t * c) = mS S c * mS S (t * typ S (v / t)) →
        typ S (v / t) = c) := by
  set u := v / t with hudef
  set d := typ S u with hd
  set bv := bPart S (ell v) with hbv
  set bu := bPart S (ell u) with hbu
  obtain ⟨hc0, hcS, hcφ, -⟩ := mS_spec hc
  obtain ⟨htd0, htdS, htdφ, -⟩ := mS_spec htd
  have hbvS : PrimesIn Sᶜ bv := (split_spec S (ell_spec hv).1.1).2.2
  have hbuS : PrimesIn Sᶜ bu := (split_spec S (ell_spec hu).1.1).2.2
  have hbv0 : 0 < bv := (pos_parts S hv).2
  have hbu0 : 0 < bu := (pos_parts S hu).2
  -- v = t c φ(bv), u = c φ(bv), u = d φ(bu)
  have hv' : v = t * c * bv.totient := by rw [← htc]; exact v_eq_typ S hv
  have hu' : u = c * bv.totient := by
    rw [hudef, hv', Nat.mul_assoc, Nat.mul_div_cancel_left _ ht]
  have hu'' : u = d * bu.totient := v_eq_typ S hu
  -- the two replacement preimages
  have h1 : ell v ≤ mS S (t * d) * bu := by
    refine (ell_spec hv).2 _ (Nat.mul_pos htd0 hbu0) ?_
    rw [Nat.totient_mul (coprime_of_primesIn_compl htdS hbuS), htdφ, Nat.mul_assoc, ← hu'', hu',
      ← Nat.mul_assoc, ← hv']
  have h2 : ell u ≤ mS S c * bv := by
    refine (ell_spec hu).2 _ (Nat.mul_pos hc0 hbv0) ?_
    rw [Nat.totient_mul (coprime_of_primesIn_compl hcS hbvS), hcφ, ← hu']
  have ev : ell v = mS S (t * c) * bv := by rw [ell_eq_parts S hv, htc]
  have eu : ell u = mS S d * bu := ell_eq_parts S hu
  rw [ev] at h1; rw [eu] at h2
  -- mS d · mS(tc) · bu ≤ mS c · bv · mS(tc) ≤ mS c · mS(td) · bu
  have k1 : mS S d * bu * mS S (t * c) ≤ mS S c * bv * mS S (t * c) := Nat.mul_le_mul_right _ h2
  have k2 : mS S c * (mS S (t * c) * bv) ≤ mS S c * (mS S (t * d) * bu) := Nat.mul_le_mul_left _ h1
  have chain : mS S d * mS S (t * c) * bu ≤ mS S c * mS S (t * d) * bu := by
    calc mS S d * mS S (t * c) * bu = mS S d * bu * mS S (t * c) := by ring
      _ ≤ mS S c * bv * mS S (t * c) := k1
      _ = mS S c * (mS S (t * c) * bv) := by ring
      _ ≤ mS S c * (mS S (t * d) * bu) := k2
      _ = mS S c * mS S (t * d) * bu := by ring
  refine ⟨Nat.le_of_mul_le_mul_right chain hbu0, fun heq => ?_⟩
  -- equality: then mS d · bu = mS c · bv, so ℓ(u) = mS c · bv and the S-parts agree
  have htc0 : 0 < mS S (t * c) := by
    have : 0 < ell v := (ell_spec hv).1.1
    rw [ev] at this; exact Nat.pos_of_mul_pos_right this
  have e1 : mS S d * bu * mS S (t * c) = mS S c * bv * mS S (t * c) := by
    apply le_antisymm k1
    have : mS S c * bv * mS S (t * c) ≤ mS S d * mS S (t * c) * bu := by
      calc mS S c * bv * mS S (t * c) = mS S c * (mS S (t * c) * bv) := by ring
        _ ≤ mS S c * (mS S (t * d) * bu) := k2
        _ = mS S c * mS S (t * d) * bu := by ring
        _ = mS S d * mS S (t * c) * bu := by rw [heq]
    calc mS S c * bv * mS S (t * c) ≤ mS S d * mS S (t * c) * bu := this
      _ = mS S d * bu * mS S (t * c) := by ring
  have e2 : mS S d * bu = mS S c * bv := Nat.eq_of_mul_eq_mul_right htc0 e1
  have hdS : SPre S d := typ_SPre S hu
  obtain ⟨hd0, hdS', hdφ, -⟩ := mS_spec hdS
  have hpos : 0 < mS S d * bu := Nat.mul_pos hd0 hbu0
  have := (Erdos417.MatchingM.split_unique hpos hdS' hbuS hcS hbvS e2).1
  rw [← hdφ, ← hcφ, this]

/-- **Josepho's projection (4), pointwise.** -/
theorem jo_project (S : Set ℕ) (St : Finset ℕ) (hSt : ∀ d ∈ St, SPre S d) {t j c v : ℕ} (ht : 0 < t)
    (hv : IsTotient v) (htc : typ S v = t * c) (hcSt : c ∈ St) (htcSt : t * c ∈ St)
    (hF : Fsel S St t j c) :
    t ∣ v ∧ IsTotient (v / t) ∧ (typ S (v / t) ∉ St ∨ Fsel S St t j (typ S (v / t))) := by
  have hc := hSt c hcSt
  obtain ⟨hc0, hcS, hcφ, -⟩ := mS_spec hc
  set bv := bPart S (ell v) with hbv
  have hbvS : PrimesIn Sᶜ bv := (split_spec S (ell_spec hv).1.1).2.2
  have hbv0 : 0 < bv := (pos_parts S hv).2
  have hv' : v = t * c * bv.totient := by rw [← htc]; exact v_eq_typ S hv
  have hu' : v / t = c * bv.totient := by rw [hv', Nat.mul_assoc, Nat.mul_div_cancel_left _ ht]
  have hdvd : t ∣ v := ⟨c * bv.totient, by rw [hv', Nat.mul_assoc]⟩
  have hu : IsTotient (v / t) := ⟨mS S c * bv, Nat.mul_pos hc0 hbv0, by
    rw [Nat.totient_mul (coprime_of_primesIn_compl hcS hbvS), hcφ, hu']⟩
  refine ⟨hdvd, hu, ?_⟩
  by_cases hdSt : typ S (v / t) ∈ St
  · right
    set d := typ S (v / t) with hd
    rcases hF with h0 | hn | hcj | hlt
    · exact Or.inl h0
    · exact absurd htcSt hn
    · by_cases htd : t * d ∈ St
      · obtain ⟨hle, heq⟩ := jo_compare S hv ht hc htc hu (hSt _ htd)
        rcases lt_or_eq_of_le hle with hlt' | heq'
        · subst hcj; exact Or.inr (Or.inr (Or.inr hlt'))
        · exact Or.inr (Or.inr (Or.inl ((heq heq').trans hcj)))
      · exact Or.inr (Or.inl htd)
    · by_cases htd : t * d ∈ St
      · obtain ⟨hle, -⟩ := jo_compare S hv ht hc htc hu (hSt _ htd)
        refine Or.inr (Or.inr (Or.inr ?_))
        -- mS d · mS(tc) ≤ mS c · mS(td) and mS c · mS(tj) < mS j · mS(tc)
        obtain ⟨htc0, -⟩ := mS_spec (hSt _ htcSt)
        obtain ⟨htd0, -⟩ := mS_spec (hSt _ htd)
        have a1 : mS S d * mS S (t * c) * mS S (t * j) ≤ mS S c * mS S (t * d) * mS S (t * j) :=
          Nat.mul_le_mul_right _ hle
        have a2 : mS S c * mS S (t * j) * mS S (t * d) < mS S j * mS S (t * c) * mS S (t * d) :=
          Nat.mul_lt_mul_of_pos_right hlt htd0
        have a3 : mS S d * mS S (t * j) * mS S (t * c) < mS S j * mS S (t * d) * mS S (t * c) := by
          calc mS S d * mS S (t * j) * mS S (t * c) = mS S d * mS S (t * c) * mS S (t * j) := by ring
            _ ≤ mS S c * mS S (t * d) * mS S (t * j) := a1
            _ = mS S c * mS S (t * j) * mS S (t * d) := by ring
            _ < mS S j * mS S (t * c) * mS S (t * d) := a2
            _ = mS S j * mS S (t * d) * mS S (t * c) := by ring
        exact Nat.lt_of_mul_lt_mul_right a3
      · exact Or.inr (Or.inl htd)
  · exact Or.inl hdSt

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.jo_compare
#print axioms OAI.TotientAsymptotic.Erdos417F.jo_project
