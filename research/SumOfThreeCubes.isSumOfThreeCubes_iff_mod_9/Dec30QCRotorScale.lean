import Dec30QCRotorInput

/-! Uniform bounds after shifting to an interior product. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


omit ρ in
theorem scaled {Y Q C H r A L : ℝ} {d : ℤ} {u v : T}
    (hY : 0 < Y) (hC : 0 ≤ C) (hr : 0 ≤ r) (hH : 1 ≤ H)
    (hQ : Y ≤ Q) (hj : Q ≤ H*Y) (ha : A = r*Q)
    (he : u-d • v = ((L / Y^4 : ℝ) : T))
    (hl : |L|^3 ≤ C*A*Y^11) (hd : |(d:ℝ)|^3*A^2 ≤ C*Y^2) :
    Match (C*H) r u v := by
  subst A
  refine ⟨d,?_,?_⟩
  · rw [mul_pow, ← mul_assoc] at hd
    have h : |(d:ℝ)|^3*r^2 ≤ C :=
      le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hY.le hQ 2) (by positivity)).trans hd) (by positivity)
    exact h.trans (le_mul_of_one_le_right hC hH)
  · rw [he]
    apply (pow_le_pow_left₀ (norm_nonneg _) (circle_bound _) 3).trans
    rw [abs_div,abs_of_pos (by positivity : 0 < Y^4),div_pow,div_le_iff₀ (by positivity)]
    apply hl.trans
    rw [show C*H*r*(Y^4)^3=C*(r*(H*Y))*Y^11 by ring]
    gcongr

theorem Input.test {C : ℤ} {w z : ℤ} {Y H : ℕ} [NeZero (Y^4 : ℕ)]
    (f : Input P C Y w z) (h : Free P (Y^4)) (hY : 0 < Y) (hC : 0 ≤ C) (hH : 1 ≤ H)
    {c v : V} (hQ : Y ≤ P.prod c) (hj : P.prod c ≤ H*Y) {g : G} (e : up v = g + up c) :
    Match ((C:ℝ)*H) (Real.exp (P.w g)) (sh (-up c) (ch h w) (-g))
      (sh (up c) (ch h z) g) := by
  obtain ⟨L,d,hc,hl,hd⟩ := f v
  have ha : (P.prod v:ℝ) = Real.exp (P.w g) * P.prod c := by
    rw [← P.prod_up,e,map_add,Real.exp_add,P.prod_up]
  apply scaled (Y:=Y) (d:=d) (L:=L) (by positivity) (by exact_mod_cast hC)
    (Real.exp_pos _).le (by exact_mod_cast hH) (by exact_mod_cast hQ)
    (by exact_mod_cast hj) ha
  · rw [sh,sh, ← neg_add,← e]
    simpa only [Nat.cast_pow] using congr_ch (w:=w) (z:=z) (L:=L) (d:=d) h v
      (by simpa only [Nat.cast_pow] using hc)
  · exact_mod_cast hl
  · exact_mod_cast hd

#print axioms Input.test

end
end Rotor

end ThreeCubesResearch.QC
