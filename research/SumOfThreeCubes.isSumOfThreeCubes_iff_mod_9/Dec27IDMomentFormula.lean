import Dec27IDMomentBound

/-! The rational formula resulting when two coordinates have the same slope. -/
namespace ThreeCubesResearch.ID.Translate.Moment

variable {A B C r G z n d : ℚ}

theorem formula (hg : G≠0) (hn : n≠0) (h₀ : A+B^3=G)
    (h₁ : A*r+B^2*C=0) (h₂ : A*r^2+B*C^2=2*G)
    (hp : A*(1+r)^3+(B+C)^3=n) (hd : 27*G=n*(1-d)) (hz : z=3*B+d*(B+C)) :
    r≠0 ∧ z^3*((r+4)*(2*r-1))^4*(r^2+2)=n*(8*r^3-3*r^2+24*r+8)^3 := by
  have hC : r*C= -2*B := by
    apply mul_right_cancel₀ hg
    linear_combination -B*h₂+(B*r+C)*h₁-r*C*h₀
  have hr : r≠0 := by
    intro hzero
    subst r
    have hz' : B=0 := by linarith only [hC]
    rw [hz'] at h₂
    apply hg
    linarith only [h₂]
  have hA : r^2*A=2*B^3 := by linear_combination r*h₁-B^2*hC
  have hG : r^2*G=(r^2+2)*B^3 := by linear_combination -r^2*h₀+hA
  let F := (r+4)*(2*r-1)
  have hF : r^3*n=F*(r^2+2)*B^3 := by
    calc
      _ = r*(r^2*A)*(1+r)^3+(r*B+r*C)^3 := by rw [←hp]; ring
      _ = _ := by rw [hA,hC]; unfold F; ring
  have hL : r*n=F*G := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    linear_combination hF-F*hG
  have hd' : d*F=F-27*r := by
    apply mul_left_cancel₀ hn
    linear_combination F*hd+27*hL
  have hz' : z*r*F=B*(8*r^3-3*r^2+24*r+8) := by
    calc
      _ = 3*B*r*F+(d*F)*(r*B+r*C) := by rw [hz];ring
      _ = _ := by rw [hd',hC];unfold F;ring
  change r≠0 ∧ z^3*F^4*(r^2+2)=n*(8*r^3-3*r^2+24*r+8)^3
  refine ⟨hr,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 hr)
  calc
    _ = (z*r*F)^3*F*(r^2+2) := by ring
    _ = (F*(r^2+2)*B^3)*(8*r^3-3*r^2+24*r+8)^3 := by rw [hz'];ring
    _ = _ := by rw [←hF];ring

theorem hard {N Z : ℤ} (h₃ : 3∣N) (h₉ : ¬9∣N) (hZ : ¬3∣Z)
    (hr : r≠0)
    (he : (Z:ℚ)^3*((r+4)*(2*r-1))^4*(r^2+2)=N*(8*r^3-3*r^2+24*r+8)^3) :
    ¬Free N := by
  let a := r.num
  let b := (r.den:ℤ)
  have h : r=(a:ℚ)/b := by unfold a b;rw [Int.cast_natCast,Rat.num_div_den]
  have hb : b≠0 := by unfold b;exact_mod_cast r.den_ne_zero
  have ha : a≠0 := by
    intro h₁
    rw [h,h₁] at hr
    simp at hr
  refine must_repeat h₃ h₉ hZ r.isCoprime_num_den ?_ ha hb
  unfold scalar numerator
  rw [h] at he
  have hb' : (b:ℚ)≠0 := by exact_mod_cast hb
  field_simp at he
  unfold a b at he
  apply Int.cast_injective (α:=ℚ)
  push_cast at he ⊢
  linear_combination he

#print axioms formula
#print axioms hard

end ThreeCubesResearch.ID.Translate.Moment
