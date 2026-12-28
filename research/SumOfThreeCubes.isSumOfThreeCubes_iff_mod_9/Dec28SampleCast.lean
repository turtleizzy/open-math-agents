import Dec28SampleFull
import Dec28SANorm

/-! Cast the three original integer functions before applying the normalized equations. -/
namespace ThreeCubesResearch.SampleHeight

open NormGrid CubicBalance CubicBalance.SkewAlgebra

theorem actual (n C D t : ℤ) (U : Vec ℤ) :
    let g := gBlock (n:ℚ) C D t
    let e := realBlock (n:ℚ) C D t U.r U.s U.t
    let i := imagBlock (n:ℚ) C D t U.r U.s U.t
    ((system n C D U t 0:ℚ)=g) ∧
    ((system n C D U t 1:ℚ)=e+i) ∧ ((system n C D U t 2:ℚ)=2*i) := by
  dsimp only
  simp only [system,psi_eq]
  change ((N n (G n C D t):ℤ):ℚ)=_ ∧
    ((realBlock n C D t U.r U.s U.t+imagBlock n C D t U.r U.s U.t:ℤ):ℚ)=_ ∧
    ((2*imagBlock n C D t U.r U.s U.t:ℤ):ℚ)=_
  simp only [gBlock,G,CubicBalance.W,N,realBlock,realNorm,imagBlock,imagNorm]
  push_cast
  exact ⟨rfl,rfl,rfl⟩

theorem params {n k C D : ℤ} {U : Vec ℤ} {P : ℕ} (s : Seed n P k C D U) :
    let x := (n:ℚ)/(k:ℚ)^3
    let e := (scaleTwo n:ℚ)
    let i := (k:ℚ)
    e≠0 ∧ i≠0 ∧ ↑n=i^3*x ∧ e^2*C=i^4*a x ∧ e^2*D=i^3*delta x ∧
      e*U.r= -i^2 ∧ e*U.s=2*i ∧ e*U.t=2 := by
  have pk : 0<k := by linarith [s.chart.big,abs_nonneg n]
  have hk : (k:ℚ)≠0 := by positivity
  have pe : (scaleTwo n:ℚ)≠0 := by unfold scaleTwo;split <;> norm_num
  refine ⟨pe,hk,by field_simp,?_,?_,by exact_mod_cast s.re,
    by exact_mod_cast s.lin,by exact_mod_cast s.quad⟩
  · rw [show (scaleTwo n:ℚ)^2*C=(k:ℚ)^4+8*n*k by exact_mod_cast s.chart.c]
    unfold a;field_simp
  rw [show (scaleTwo n:ℚ)^2*D=4*((k:ℚ)^3-n) by exact_mod_cast s.chart.d]
  unfold delta b;field_simp

#print axioms actual
#print axioms params

end ThreeCubesResearch.SampleHeight
