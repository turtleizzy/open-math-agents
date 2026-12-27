import Dec27MarkedField

/-! Finite field checks in the norm construction and a simultaneous choice of two norms. -/
namespace ThreeCubesResearch.Linked

open Dec27GE MarkedShift
variable {p : ℕ} [Fact p.Prime]

private theorem small (h : 5 ≤ p) (h' : p < 23) :
    p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
  have pr : p.Prime := Fact.out
  interval_cases p <;> first | decide | exact (by decide : ¬ Nat.Prime _) pr | norm_num at pr

set_option maxHeartbeats 3000000 in
theorem split_product (h : 5 ≤ p) (d : ZMod p) (hd : d ≠ 0) :
    (∃ u v : ZMod p, u*v*(u+v)=d) ↔ ¬(p=7 ∧ (d=3 ∨ d=4)) := by
  by_cases hp : 23 ≤ p
  · obtain ⟨x,y,hx,hy,e⟩ := weighted_unit_cubes hp one_ne_zero hd
    refine iff_of_true ⟨x^2/y,y^2/x,?_⟩ (by omega)
    rw [show x^2/y*(y^2/x)*(x^2/y+y^2/x) = x^3+y^3 by field_simp]
    simpa using e
  rcases small h (by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +revert +kernel

set_option maxHeartbeats 3000000 in
theorem zero_slope (h : 5 ≤ p) (d : ZMod p) (hd : d ≠ 0)
    (w : ZMod p) (hw : w = 1 ∨ w = -2) :
    (∃ z b : ZMod p, b ≠ 0 ∧ z^3+w*b^3=d) ↔ ¬(p=7 ∧ w=1 ∧ (d=3 ∨ d=4)) := by
  by_cases hp : 23 ≤ p
  · have e : w ≠ 0 := by
      rcases hw with rfl|rfl
      · exact one_ne_zero
      intro h0
      have g : ((2:ℕ):ZMod p)=0 := by simpa using h0
      exact Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)
        ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp g)
    obtain ⟨x,y,_,hy,he⟩ := weighted_unit_cubes hp e hd
    exact iff_of_true ⟨x,y,hy,he⟩ (by omega)
  rcases hw with rfl|rfl <;>
    rcases small h (by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +revert +kernel

theorem simultaneous (h : 5 ≤ p) (d a b : ZMod p) (hab : a*b=1)
    (hd : ∀ z : ZMod p, z^3 ≠ d) :
    ∃ U V t z : ZMod p, U ≠ 0 ∧ V ≠ 0 ∧ t ≠ 0 ∧
      a*U+b*V=1 ∧ z^3+U*V*t^3=d := by
  obtain ⟨z,u,v,_,huv,e⟩ := good_field h d
  have ht : u+v ≠ 0 := fun e' => hd z (by simpa [e'] using e)
  have ha := left_ne_zero_of_mul (show a*b≠0 by rw [hab];exact one_ne_zero)
  have hb := right_ne_zero_of_mul (show a*b≠0 by rw [hab];exact one_ne_zero)
  refine ⟨b*u/(u+v),a*v/(u+v),u+v,z,
    div_ne_zero (mul_ne_zero hb (left_ne_zero_of_mul huv)) ht,
    div_ne_zero (mul_ne_zero ha (right_ne_zero_of_mul huv)) ht,ht,?_,?_⟩
  · field_simp
    exact hab
  · field_simp
    linear_combination e + u*v*(u+v)*hab

#print axioms split_product
#print axioms zero_slope
#print axioms simultaneous
end ThreeCubesResearch.Linked
