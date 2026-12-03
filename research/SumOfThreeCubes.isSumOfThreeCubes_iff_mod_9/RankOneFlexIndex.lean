import Mathlib

/-! Index arithmetic for reduction to a finite list of torsion translates. -/
namespace ThreeCubesResearch.RankOneFlexIndex

theorem lift_positive_unit {a L e : ℕ} (hL : 0 < L) (he : 0 < e)
    (ha : a.Coprime L) :
    ∃ r : ℕ, 0 < r ∧ r ≡ a [MOD L] ∧ r.Coprime (L * e) := by
  have hM := Nat.mul_pos hL he
  let : NeZero (L * e) := ⟨hM.ne'⟩
  have div : L ∣ L * e := dvd_mul_right ..
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective div (ZMod.unitOfCoprime a ha)
  let v := (u : ZMod (L * e)).val
  have hv : (v : ZMod L) = a := by
    have h := congrArg (fun x : (ZMod L)ˣ => (x : ZMod L)) hu
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at h
    calc
      (v : ZMod L) = ZMod.cast (v : ZMod (L * e)) := (ZMod.cast_natCast div v).symm
      _ = (a : ZMod L) := by simpa [v] using h
  refine ⟨v + L * e, by omega, ?_, Nat.coprime_add_self_left.mpr (ZMod.val_coe_unit_coprime u)⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] using hv

theorem coprime_multipliers {r b e : ℕ} (hr : r.Coprime (e*b)) :
    r.Coprime (r + e*b) :=
  Nat.coprime_self_add_right.mpr hr

theorem shift_repeated {G : Type*} [AddCommGroup G] (σ : G) {e r b : ℕ}
    (he : e • σ = 0) : (r+e*b) • σ = r • σ := by
  rw [add_nsmul, Nat.mul_comm e b, mul_smul, he, smul_zero, add_zero]

theorem residual_in_boundary {G : Type*} [AddCommGroup G]
    (H σ τ : G) (K : AddSubgroup G) {a r d e₀ : ℤ}
    (he : e₀ • σ ∈ K) (hr : r • σ = τ) (cong : e₀ ∣ r-a) :
    (a*d) • H + τ - a • (d • H + σ) ∈ K := by
  have eq : (a*d) • H + τ - a • (d • H + σ) = (r-a) • σ := by
    rw [mul_smul, ← hr, smul_add, sub_zsmul]
    abel
  rw [eq]
  obtain ⟨s, hs⟩ := cong
  rw [hs, mul_comm e₀ s, mul_smul]
  exact K.zsmul_mem he s

#print axioms lift_positive_unit
#print axioms coprime_multipliers
#print axioms shift_repeated
#print axioms residual_in_boundary
end ThreeCubesResearch.RankOneFlexIndex
