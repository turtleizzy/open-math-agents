import Dec27TurnLift

/-! Arithmetic on a diagonal plane with a rational point and coprime coordinates. -/

namespace ThreeCubesResearch.ICN.Diagonal

open ReciprocalPlane.Turn ResidualPadic

variable {p : ℕ} [Fact p.Prime] {n m z d : ℤ}

def PrimitiveLocal (p : ℕ) [Fact p.Prime] (n m : ℤ) : Prop :=
  ∃ x y : ℤ_[p], x ^ 3 + (m : ℤ_[p]) * y ^ 3 = n ∧ (IsUnit x ∨ IsUnit y)

theorem coprime_residue {a b : ℤ} (h : IsCoprime a b) (ha : (a : ZMod p) = 0) :
    (b : ZMod p) ≠ 0 := by
  obtain ⟨u,v,h⟩ := h
  have e := congrArg (Int.cast : ℤ → ZMod p) h
  intro hb
  simp [ha,hb] at e

theorem at_integral (e : z ^ 3 + m = n * d ^ 3) (hd : (d : ZMod p) ≠ 0) :
    PrimitiveLocal p n m := by
  have hu : IsUnit (d : ℤ_[p]) := unit_of_res (by simpa using hd)
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨(z : ℤ_[p]) * w, w, ?_, Or.inr ?_⟩
  · have E := congrArg (Int.cast : ℤ → ℤ_[p]) e
    push_cast at E
    rw [mul_pow, ← add_mul, E, mul_assoc, ← mul_pow, hw]
    ring
  · exact isUnit_iff_exists_inv.mpr ⟨d, mul_comm _ _ |>.trans hw⟩

theorem at_pole (large : 11 ≤ p) (e : z ^ 3 + m = n * d ^ 3)
    (hz : (z : ZMod p) ≠ 0) (hn : (n : ZMod p) ≠ 0) (hd : (d : ZMod p) = 0) :
    PrimitiveLocal p n m := by
  have hm : (m : ZMod p) ≠ 0 := by
    intro h
    have E := congrArg (Int.cast : ℤ → ZMod p) e
    apply pow_ne_zero 3 hz
    simpa [h,hd] using E
  obtain ⟨x,y,hxy⟩ := lift (regular large hm hn)
  refine ⟨x,y,hxy,?_⟩
  by_cases hx : PadicInt.toZMod x = 0
  · right
    apply unit_of_res
    intro hy
    have E := congrArg PadicInt.toZMod hxy
    apply hn
    simpa [hx,hy] using E.symm
  · exact Or.inl (unit_of_res hx)

theorem everywhere (e : z ^ 3 + m = n * d ^ 3)
    (h : IsCoprime d (n * z)) (small : p < 11 → (d : ZMod p) ≠ 0) :
    PrimitiveLocal p n m := by
  by_cases hd : (d : ZMod p) = 0
  · have haux := coprime_residue h hd
    rw [Int.cast_mul, mul_ne_zero_iff] at haux
    exact at_pole (le_of_not_gt fun hs ↦ small hs hd) e haux.2 haux.1 hd
  exact at_integral e hd

theorem cube_at_coefficient (e : z ^ 3 + m = n * d ^ 3)
    (h : IsCoprime m (3 * n * d)) (hm : (m : ZMod p) = 0) :
    ∃ x : ℤ_[p], IsUnit x ∧ x ^ 3 = n := by
  have haux := coprime_residue h hm
  push_cast at haux
  rw [mul_ne_zero_iff, mul_ne_zero_iff] at haux
  have hp : p ≠ 3 := by
    intro h3
    subst p
    have he : (3 : ZMod 3) = 0 := by simpa using ZMod.natCast_self 3
    exact haux.1.1 he
  let a := (z : ZMod p) / d
  have ha : a ^ 3 = n := by
    have E := congrArg (Int.cast : ℤ → ZMod p) e
    dsimp [a]
    rw [div_pow, div_eq_iff (pow_ne_zero 3 haux.2)]
    simpa [hm] using E
  have ha0 : a ≠ 0 := by
    intro he
    apply haux.1.2
    rw [← ha, he]
    ring
  obtain ⟨x,hx,hr⟩ := cubic_lift hp n ha0 ha
  exact ⟨x, unit_of_res (hr.symm ▸ ha0), hx⟩

theorem recover {u v x y n : ℤ} (e : x ^ 3 + (u ^ 3 + v ^ 3) * y ^ 3 = n) :
    SumOfThreeCubes.IsSumOfThreeCubes n := by
  exact ⟨u * y, v * y, x, by rw [← e]; ring⟩

#print axioms everywhere
#print axioms cube_at_coefficient
#print axioms recover

end ThreeCubesResearch.ICN.Diagonal
