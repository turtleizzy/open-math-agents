import Dec29ICNDiagonalLocal

/-! Local diagonal solutions with the multiplier a unit, including at every
prime of the given rational point's denominator. -/

namespace ThreeCubesResearch.ICN.Diagonal

open ReciprocalPlane.Turn ResidualPadic

variable {p : ℕ} [Fact p.Prime] {n m z d : ℤ}

def UnitLocal (p : ℕ) [Fact p.Prime] (n m : ℤ) : Prop :=
  ∃ x y : ℤ_[p], x ^ 3 + (m : ℤ_[p]) * y ^ 3 = n ∧ IsUnit y

private theorem residue_unit (big : 11 ≤ p)
    (hm : (m : ZMod p) = -(z : ZMod p) ^ 3)
    (hz : (z : ZMod p) ≠ 0) (hn : (n : ZMod p) ≠ 0) :
    ∃ x y : ZMod p, x ^ 3 + (m : ZMod p) * y ^ 3 = n ∧ y ≠ 0 := by
  have hm0 : (m : ZMod p) ≠ 0 := hm ▸ neg_ne_zero.mpr (pow_ne_zero 3 hz)
  obtain ⟨x,y,e,_⟩ := regular big hm0 hn
  by_cases hy : y = 0
  · have h : x ^ 3 = n := by simpa [hy] using e
    have hx : x ≠ 0 := by
      intro he
      apply hn
      rw [← h,he]
      ring
    refine ⟨0,-x / (z : ZMod p), ?_, div_ne_zero (neg_ne_zero.mpr hx) hz⟩
    rw [hm,← h]
    field_simp
    ring
  exact ⟨x,y,e,hy⟩

theorem pole_unit (big : 11 ≤ p) (e : z ^ 3 + m = n * d ^ 3)
    (hz : (z : ZMod p) ≠ 0) (hn : (n : ZMod p) ≠ 0) (hd : (d : ZMod p) = 0) :
    UnitLocal p n m := by
  have hm : (m : ZMod p) = -(z : ZMod p) ^ 3 := by
    have E := congrArg (Int.cast : ℤ → ZMod p) e
    push_cast at E
    rw [hd] at E
    linear_combination E
  obtain ⟨x,y,hxy,hy⟩ := residue_unit big hm hz hn
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using prime_ne_zero (p:=p) (q:=3) (by decide) (by omega)
  have hm0 : (m : ZMod p) ≠ 0 := hm ▸ neg_ne_zero.mpr (pow_ne_zero 3 hz)
  obtain ⟨Y,hY⟩ := simple (p:=p) m ((x.val : ℤ)^3-n) y.val
    (by simp; linear_combination hxy)
    (by simpa using mul_ne_zero (mul_ne_zero h3 hm0) (pow_ne_zero 2 hy))
  refine ⟨x.val,Y,?_,?_⟩
  · push_cast at hY
    linear_combination hY
  · apply unit_of_res
    intro h
    have E := congrArg PadicInt.toZMod hY
    have hx : x ^ 3 = (n : ZMod p) := by
      apply sub_eq_zero.mp
      simpa [h] using E
    apply mul_ne_zero hm0 (pow_ne_zero 3 hy)
    linear_combination hxy - hx

theorem unit_everywhere (e : z ^ 3 + m = n * d ^ 3)
    (h : IsCoprime d (n * z)) (small : p < 11 → (d : ZMod p) ≠ 0) :
    UnitLocal p n m := by
  by_cases hd : (d : ZMod p) = 0
  · have haux := coprime_residue h hd
    rw [Int.cast_mul, mul_ne_zero_iff] at haux
    exact pole_unit (le_of_not_gt fun hs ↦ small hs hd) e haux.2 haux.1 hd
  have hu : IsUnit (d : ℤ_[p]) := unit_of_res (by simpa using hd)
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨(z : ℤ_[p]) * w, w, ?_, isUnit_iff_exists_inv.mpr ⟨d, mul_comm _ _ |>.trans hw⟩⟩
  have E := congrArg (Int.cast : ℤ → ℤ_[p]) e
  push_cast at E
  rw [mul_pow, ← add_mul, E, mul_assoc, ← mul_pow, hw]
  ring

#print axioms unit_everywhere

end ThreeCubesResearch.ICN.Diagonal
