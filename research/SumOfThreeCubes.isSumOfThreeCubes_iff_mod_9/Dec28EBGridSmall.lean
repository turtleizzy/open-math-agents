import Dec28EBGridLimit

namespace ThreeCubesResearch.FixedGrid

open NormGrid QuadraticAlgebra
variable {R : Type*} [CommRing R]

theorem real_cube (v : E R) :
    (v^3).re=v.re^3+v.im^3-3*v.re*v.im^2 := by
  simp only [pow_succ,pow_zero,one_mul,re_mul,im_mul]
  ring

theorem imag_cube (v : E R) :
    (v^3).im=3*v.re*v.im*(v.re-v.im) := by
  simp only [pow_succ,pow_zero,one_mul,re_mul,im_mul]
  ring

private theorem nine : ∀ x y z : ZMod 9, x^3+y^3+z^3=3 → 3*y≠0 := by decide +kernel

private theorem product : ∀ a b : ZMod 9, 3*b≠0 → 3*(a*b)=0 → 3*a=0 := by decide +kernel

private theorem ramified (B : Vec (E (ZMod 9))) :
    3*(N (put 3) B).im=0 := by
  have v : (9:ZMod 9)=0 := by decide
  have g : ∃ t : E (ZMod 9), N (put 3) B=B.r^3+put 3*t := by
    exact ⟨B.s^3+put 3*B.t^3-3*B.r*B.s*B.t,by unfold N;ring⟩
  obtain ⟨t,e⟩ := g
  rw [e,im_add,imag_cube,im_mul]
  unfold put
  dsimp
  linear_combination (B.r.re*B.r.im*(B.r.re-B.r.im)+t.im)*v

theorem divisible_three {m : ℤ} (h : Local 3 m) : 3∣m := by
  by_cases z : m=0
  · rw [z];exact dvd_zero _
  obtain ⟨A,B,x,y,z,a,e⟩ := h.full z 9 (by decide)
  norm_num at a e
  have u := ramified B
  rw [a.col] at u
  have g := product _ _ (nine _ _ _ e) u
  have c : (9:ℤ)∣3*m := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by simpa using g)
  omega

#print axioms divisible_three

end ThreeCubesResearch.FixedGrid
