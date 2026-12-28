import Dec28EBGridSmall

namespace ThreeCubesResearch.FixedGrid

open NormGrid QuadraticAlgebra
variable {R : Type*} [CommRing R]

private theorem cube_zero : ∀ a : ZMod 27, 9*a^3=0 → a^3=0 ∧ 9*a=0 := by
  decide +kernel

private theorem pair_zero : ∀ a b : ZMod 27,
    a^3+b^3-3*a*b^2+3*a*b*(a-b)=0 → 9*a=0 ∧ 9*b=0 := by
  decide +kernel

private theorem cross_zero : ∀ a b : ZMod 27, 9*a=0 → 9*b=0 → 3*a*b=0 := by
  decide +kernel

theorem zero_lift {m x y z : ZMod 27} {U : Vec (ZMod 27)} {V : Vec (E (ZMod 27))}
    (h : Lift 0 m U V x y z) (d : 9*m=0) :
    3*m=0 ∧ m*x=0 ∧ m*y=0 := by
  have bl := h.balance
  simp [N] at bl
  obtain ⟨v,u⟩ := cube_zero U.r (by rw [bl,←mul_assoc,d,zero_mul])
  have c : V.r^3=⟨m*x,m*y⟩ := by
    have t : put (0:ZMod 27)=0 := rfl
    simpa [N,t] using h.col
  have f := congrArg re c
  have g := congrArg im c
  rw [real_cube] at f
  rw [imag_cube] at g
  dsimp only at f g
  obtain ⟨a,b⟩ := pair_zero V.r.re V.r.im (by rw [f,g,←mul_add,←bl,v])
  have i := congrArg Vec.s h.row
  simp only [mul,factor,sc,thetaSub,zero_mul,add_zero,mul_one,norm_eq,pol] at i
  have aa := cross_zero _ _ a a
  have bb := cross_zero _ _ b b
  have ab := cross_zero _ _ a b
  have ua := cross_zero _ _ u a
  have ub := cross_zero _ _ u b
  refine ⟨?_,?_,?_⟩
  · linear_combination -3*i + U.s*(aa-ab+bb) + (2*V.s.re-V.s.im)*ua+(2*V.s.im-V.s.re)*ub
  · have r := cube_zero V.r.re (by rw [show 9*V.r.re^3=9*V.r.re*V.r.re^2 by ring,a,zero_mul])
    have t := cube_zero V.r.im (by rw [show 9*V.r.im^3=9*V.r.im*V.r.im^2 by ring,b,zero_mul])
    linear_combination -f+r.1+t.1-V.r.im*ab
  linear_combination -g+(V.r.re-V.r.im)*ab

theorem divisible_nine {m : ℤ} (h : Local 108 m) (j : 3∣m) : 9∣m := by
  obtain ⟨U,V,x,y,z,u⟩ := h 27 (by decide)
  rw [show ((108:ℤ):ZMod 27)=0 by decide] at u
  have d : 9*(m:ZMod 27)=0 := by
    obtain ⟨a,rfl⟩ := j
    push_cast
    rw [←mul_assoc,show (9:ZMod 27)*3=0 by decide,zero_mul]
  have q := (zero_lift u d).1
  have t : (27:ℤ)∣3*m := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mp (by simpa using q)
  omega

#print axioms zero_lift
#print axioms divisible_nine

end ThreeCubesResearch.FixedGrid
