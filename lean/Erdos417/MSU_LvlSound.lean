import Erdos417.MSU_LvlDef
import Erdos417.MSU_RowSound
namespace MSU
/-- tree-form level step: NodeOK of the next table gives NodeOK of this table -/
theorem levelT_sound (SC p : ℕ) (ps : List ℕ) (hps : ∀ q ∈ p :: ps, q.Prime) (hnd : (p :: ps).Nodup)
    (cur t : Tr) (ht : NodeOK SC ps t) (hok : levelOKT p cur t SC = true) : NodeOK SC (p :: ps) cur := by
  have hp : p.Prime := hps p (by simp)
  have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
  have hall := allT_spec _ cur hok
  unfold NodeOK
  have gen : ∀ s : Tr, TAll (fun k v => Nat.ble v (rowSum p k t SC 64 1 true) = true) s →
      TAll (fun k v => (v : ℝ) ≤ SC * Hs (p :: ps) k) s := by
    intro s
    induction s with
    | lf => intro _; trivial
    | nd l k v r ihl ihr =>
      intro ⟨hl, hkv, hr⟩
      refine ⟨ihl hl, ?_, ihr hr⟩
      have h1 := Nat.le_of_ble_eq_true hkv
      have h2 := rowSum_le SC p hp ps hps' t ht k 64 0
      have hf0 : fe p 0 = 1 := by simp [fe]
      rw [hf0] at h2
      simp only [decide_true, Nat.zero_add] at h2
      have h3 := Hs_cons_ge p ps hps hnd k
      have hI : Finset.Ico 0 64 = Finset.range 64 := by ext; simp
      rw [hI] at h2
      calc (v : ℝ) ≤ (rowSum p k t SC 64 1 true : ℝ) := by exact_mod_cast h1
        _ ≤ _ := h2
        _ ≤ SC * Hs (p :: ps) k := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg SC)
  exact gen cur hall
end MSU
#print axioms MSU.levelT_sound
