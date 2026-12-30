import Dec30NXAGapTranslate

/-! A fixed Hesse cubic has a point over each prime field away from two and three. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne DGap

set_option maxHeartbeats 2000000

namespace AGap

variable {p : ℕ} [hp : Fact p.Prime]

def Good (p : ℕ) : Prop :=
  ∃ u v : ZMod p, u^3+4*v^3-6*u*v=6

theorem large_field (i : 13<p) : Good p := by
  by_contra hn
  have z : (2:ZMod p)≠0 := by simpa using small_unit 2 (by decide) (by omega : 2<p)
  have w : (3:ZMod p)≠0 := by simpa using small_unit 3 (by decide) (by omega : 3<p)
  let h := (p-1)/2
  have j : p-1=2*h := by unfold h;have := hp.out.eq_two_or_odd;omega
  apply translated i j
  intro v
  let P : Cubic (ZMod p) := ⟨1,0,-6*v,4*v^3-6⟩
  have eq : P.discr= -108*(-2*v^3+1)*(-2*v^3+9) := by
    dsimp [P,Cubic.discr]
    ring
  have d : P.discr≠0 := by
    rw [eq]
    have b : (-108:ZMod p)≠0 := by
      rw [show (-108:ZMod p)= -(2^2*3^3) by ring]
      exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ z) (pow_ne_zero _ w))
    intro e
    apply hn
    rcases mul_eq_zero.mp e with a|a
    · have k := (mul_eq_zero.mp a).resolve_left b
      exact ⟨-2*v^2,v,by linear_combination (4*v^3-6)*k⟩
    have t : v≠0 := by
      intro r
      have g : (9:ZMod p)≠0 := by simpa using small_unit 9 (by decide) (by omega : 9<p)
      rw [r] at a
      exact g (by simpa using a)
    refine ⟨3/v,v,?_⟩
    field_simp
    linear_combination (3-2*v^3)*a
  have sq : IsSquare P.discr := by
    by_contra b
    obtain ⟨u,k,_⟩ := CubicStep.Quad.simple P (by exact one_ne_zero) b
    dsimp [P] at k
    exact hn ⟨u,v,by linear_combination k⟩
  obtain ⟨a,e⟩ := sq
  have f : a≠0 := fun r => d (by rw [e,r,mul_zero])
  rw [←eq,e,←sq,←pow_mul,←j,ZMod.pow_card_sub_one_eq_one f]

theorem hesse (i : 3<p) : Good p := by
  by_cases j : 13<p
  · exact large_field j
  have h := hp.out
  have t : p=5 ∨ p=7 ∨ p=11 ∨ p=13 := by
    interval_cases p <;> try norm_num at h
    all_goals omega
  have h5 : Good 5 := ⟨0,4,by decide⟩
  have h7 : Good 7 := ⟨1,1,by decide⟩
  have h11 : Good 11 := ⟨0,6,by decide⟩
  have h13 : Good 13 := ⟨0,2,by decide⟩
  rcases t with e|e|e|e <;> rw [e] <;> assumption

#print axioms hesse

end AGap

end ThreeCubesResearch.NX
