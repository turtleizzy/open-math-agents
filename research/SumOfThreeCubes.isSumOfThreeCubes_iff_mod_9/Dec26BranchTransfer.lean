import Dec26BranchResidual

/-! Transfer a rational solution of the quadratic test with one congruence
to an integral triple. -/
namespace ThreeCubesResearch.Branch
open SumOfThreeCubes

private theorem extract {n s x : ℤ} {a b r : ℚ} (hs : s≠0) (hr : r≠0)
    (ha : a=36*(s:ℚ)^2*(2*x-s)*r^3)
    (hb : a^2-b^3=432*(s:ℚ)^3*(4*n-s^3)*r^6) :
    ∃ z : ℤ, n=x^3+(s-x)^3+z^3 ∧ b= -12*(s:ℚ)*z*r^2 := by
  have h : (s:ℚ)≠0 := by exact_mod_cast hs
  have hc : 4*(-b/(12*(s:ℚ)*r^2))^3=((4*(n-x^3-(s-x)^3):ℤ):ℚ) := by
    push_cast
    rw [div_pow,←mul_div_assoc]
    apply (div_eq_iff (by positivity : (12*(s:ℚ)*r^2)^3≠0)).mpr
    rw [ha] at hb
    linear_combination 4*hb
  obtain ⟨z,hz⟩ := GUCovariant.quarter_cube hc
  rw [hz] at hc
  have he : 4*z^3=4*(n-x^3-(s-x)^3) := by exact_mod_cast hc
  rw [div_eq_iff (by positivity : 12*(s:ℚ)*r^2≠0)] at hz
  exact ⟨z,by omega,by linear_combination -hz⟩

def Certificate (n s x : ℤ) (b t r : ℚ) : Prop :=
  s≠0 ∧ r≠0 ∧ residual (4*n) b t r s=0 ∧
  A (4*n) b t s=36*(s:ℚ)^2*(2*x-s)*r^3

theorem transfer {n s x : ℤ} {b t r : ℚ} (hc : Certificate n s x b t r) :
    ∃ z : ℤ, n=x^3+(s-x)^3+z^3 ∧ B (4*n) b t s= -12*(s:ℚ)*z*r^2 := by
  obtain ⟨hs,hr,he,ha⟩ := hc
  apply extract hs hr ha
  rw [residual_eq _ _ _ r,he]
  ring

theorem solve {n s x : ℤ} {b t r y : ℚ} (hs : s≠0) (hr : r≠0)
    (hl : low (4*n) b t≠0) (hy : y^2=det (4*n) b t r)
    (hh : (y-mid (4*n) b t)*s=2*low (4*n) b t)
    (ha : A (4*n) b t s=36*(s:ℚ)^2*(2*x-s)*r^3) :
    IsSumOfThreeCubes n := by
  have h : Certificate n s x b t r :=
    ⟨hs,hr,(root_iff _ _ _ _ _ hl).mpr ⟨y,hy,hh⟩,ha⟩
  obtain ⟨z,e,_⟩ := transfer h
  exact ⟨x,s-x,z,e⟩

theorem example_three : Certificate 3 8 4 (28/3) 1 (10/3) := by
  norm_num [Certificate,residual,low,mid,high,V,A]

theorem example_nineteen : Certificate 19 3 19 28 (1/5) (14/5) := by
  norm_num [Certificate,residual,low,mid,high,V,A]

#print axioms transfer
#print axioms solve
#print axioms example_three
#print axioms example_nineteen

end ThreeCubesResearch.Branch
