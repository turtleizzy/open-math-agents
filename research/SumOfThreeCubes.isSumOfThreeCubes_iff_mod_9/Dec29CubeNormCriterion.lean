import Dec29CubeNormInverse
import Dec29CubeNormEvery

/-! Every solution lifts to an integral divisor test on a family with a linear level equation. -/
namespace ThreeCubesResearch.CubeNorm

open EisensteinResidual QuadraticAlgebra

def Test (n : ℤ) := ∃ u v w k : ℤ, k≠0 ∧ base u v w k=n ∧
  ∃ e : Eis, Split k (edge u v w k) e

theorem Test.read {n : ℤ} (h : Test n) : SumOfThreeCubes.IsSumOfThreeCubes n := by
  obtain ⟨u,v,w,k,nz,rfl,e,t⟩ := h
  obtain ⟨x,y,z,_,_,g⟩ := t.read nz (identity u v w k)
  exact ⟨x,y,z,g⟩

theorem test_of_content {n x y z : ℤ} (f : n=x^3+y^3+z^3) (k : content x y z≠0) : Test n :=
  ⟨_,_,_,_,k,(param_base x y z).trans f.symm,_,param_split x y z k⟩

theorem test_cube (a : ℤ) : Test (a^3) := by
  by_cases e : a=0
  · subst a
    exact test_of_content (x:=1) (y:=0) (z:= -1) (by decide) (by decide)
  exact test_of_content (x:=0) (y:=a) (z:=0)
    (by ring) (by simp [content,e])

theorem test_iff (n : ℤ) : Test n ↔ SumOfThreeCubes.IsSumOfThreeCubes n := by
  refine ⟨Test.read,?_⟩
  rintro ⟨x,y,z,rep⟩
  by_cases e : x+y=0
  · rw [rep,show x= -y by omega,show (-y)^3+y^3+z^3=z^3 by ring]
    exact test_cube _
  by_cases t : z^2-z*y+y^2=0
  · have a : z=0 := by nlinarith [sq_nonneg (z-y)]
    have b : y=0 := by nlinarith [sq_nonneg (z-y)]
    rw [rep,a,b,show x^3+0^3+0^3=x^3 by ring]
    exact test_cube _
  exact test_of_content rep (mul_ne_zero e t)

theorem line {n u v w k : ℤ} : base u v w k=n ↔
    3*(u-v)*w+3*k=n-(u^3+v^3-3*u^2*v) := by
  unfold base
  omega

#print axioms Test.read
#print axioms test_iff
#print axioms line

end ThreeCubesResearch.CubeNorm
