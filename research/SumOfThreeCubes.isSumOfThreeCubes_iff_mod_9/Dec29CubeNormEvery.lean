import Dec29CubeNormLift

/-! Every signed level admits a cube plus a norm with arbitrarily negative third coordinate. -/
namespace ThreeCubesResearch.CubeNorm

open EisensteinResidual QuadraticAlgebra

theorem negative (n b : ℤ) :
    ∃ u v w : ℤ, u=v+1 ∧ base u v w 1=n ∧ pole u v w 1<b := by
  let v := 3*(|b| +|n| +4)+1-n
  have b0 := abs_nonneg b
  have n0 := abs_nonneg n
  have b1 := neg_le_abs b
  have n1 := le_abs_self n
  have hv : 10≤v := by unfold v;omega
  have hvb : -b+10≤v := by unfold v;omega
  obtain ⟨w,t⟩ := solve (show 3∣n+v-1 from ⟨|b| +|n| +4,by unfold v;ring⟩)
  refine ⟨v+1,v,w,rfl,t,?_⟩
  have h1 : v≤(v+1)*v := by nlinarith
  have h2 : v^2≤((v+1)*v)^2 := by nlinarith
  have e : 3*((v+1)*v)^2≤4*(face (v+1) v w).norm := by
    rw [norm_formula]
    simp only [face]
    linarith only [sq_nonneg ((v+1)*v-2*w)]
  unfold pole
  nlinarith [mul_nonneg (show 0≤v-10 by omega) (show 0≤v by omega)]

theorem every (n b : ℤ) :
    ∃ x y z : ℤ, z<b ∧ n=z^3+(x^2-x*y+y^2) := by
  obtain ⟨u,v,w,_,h,t⟩ := negative n b
  have i := lift u v w
  rw [h,norm_formula] at i
  exact ⟨_,_,_,t,i⟩

theorem modest (n : ℤ) :
    ∃ u v w : ℤ, u=v+1 ∧ -1≤v ∧ v≤1 ∧ base u v w 1=n := by
  let v := (2-n)%3-1
  have e : 3∣n+v-1 := by
    refine ⟨-((2-n)/3),?_⟩
    unfold v
    omega
  obtain ⟨w,t⟩ := solve e
  exact ⟨v+1,v,w,rfl,by unfold v;omega,by unfold v;omega,t⟩

#print axioms negative
#print axioms every
#print axioms modest

end ThreeCubesResearch.CubeNorm
