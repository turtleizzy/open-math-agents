import Dec27IDWeightRigidity
import Dec27CyDet

/-! A relative norm test over the quadratic field of discriminant 33. -/

namespace ThreeCubesResearch.IDWeight
open CycleMatrix
noncomputable section

variable {θ ω β : ℂ} {n a : ℤ} {b c : ℚ}

theorem independent (hβ : 3*β^2+3*β=2) {x y : ℚ} (h : (x:ℂ)+β^3*y=0) :
    x=0 ∧ y=0 := by
  by_cases hy : y=0
  · simp [hy] at h
    exact ⟨h,hy⟩
  have hz : (y:ℂ) ≠ 0 := by exact_mod_cast hy
  have he : ((-x/y:ℚ):ℂ)=β^3 := by
    push_cast
    apply (div_eq_iff hz).mpr
    linear_combination -h
  have hs : (18*((-x/y:ℚ):ℂ)+27)^2=825 := by
    rw [he, show 18*β^3+27=30*β+15 by linear_combination 6*(β-1)*hβ]
    linear_combination 300*hβ
  have hs' : (18*(-x/y)+27)^2=825 := by exact_mod_cast hs
  exact False.elim ((show ¬ IsSquare (825:ℚ) by norm_num)
    ⟨18*(-x/y)+27,by rw [←sq,hs']⟩)

def value (β θ : ℂ) (a : ℤ) (b c : ℚ) :=
  (c:ℂ)+a*β*θ+b*(-1-β)*θ^2

private theorem prod3 (hω : ω^2+ω+1=0) (x y z : ℂ) :
    (x+y+z)*(x+y*ω+z*ω^2)*(x+y*ω^2+z*ω)=x^3+y^3+z^3-3*x*y*z := by
  rw [show ω^2= -ω-1 by linear_combination hω]
  linear_combination -(x+y+z)*(y-z)^2*hω

theorem relative (hθ : θ^3=n) (hω : ω^2+ω+1=0) (hβ : 3*β^2+3*β=2)
    (a : ℤ) (b c : ℚ) :
    value β θ a b c*value β (θ*ω) a b c*value β (θ*ω^2) a b c =
      ↑(c^3+2*n*c*a*b-3*n^2*b^3:ℚ) + β^3*↑((n:ℚ)*(a^3-n*b^3)) := by
  have hq : (-1-β)^3= -3-β^3 := by linear_combination -hβ
  have hp : β*(-1-β)= -(2/3) := by linear_combination -hβ/3
  unfold value
  rw [mul_pow θ ω 2,mul_pow θ (ω^2) 2,fourth hω]
  push_cast
  simp only [← mul_assoc]
  rw [prod3 hω]
  rw [mul_pow (↑a*β) θ 3,mul_pow (↑b*(-1-β)) (θ^2) 3,
    mul_pow (↑b:ℂ) (-1-β) 3,hq,←pow_mul,show 2*3=3*2 by decide,pow_mul,hθ]
  linear_combination -3*(c:ℂ)*a*b*θ^3*hp + 2*(c:ℂ)*a*b*hθ

theorem norm_iff (hn : n≠0) (hθ : θ^3=n) (hω : ω^2+ω+1=0)
    (hβ : 3*β^2+3*β=2) :
    value β θ a b c*value β (θ*ω) a b c*value β (θ*ω^2) a b c = β^3*n ↔
    a=1 ∧ b=0 ∧ c=0 := by
  rw [relative hθ hω hβ]
  constructor
  · intro h
    have h0 : (n:ℚ) ≠ 0 := by exact_mod_cast hn
    obtain ⟨hs,ht⟩ := independent hβ (x:=c^3+2*n*c*a*b-3*n^2*b^3)
      (y:=(n:ℚ)*(a^3-n*b^3-1)) (by push_cast at *; linear_combination h)
    exact recognition h0 (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left h0)) hs
  rintro ⟨rfl,rfl,rfl⟩
  simp

#print axioms independent
#print axioms relative
#print axioms norm_iff

end
end ThreeCubesResearch.IDWeight
