import Mathlib
import CubicPath

/-! A boundary line cannot have a second independent mark above a noncube. -/
namespace ThreeCubesResearch.ID.Radial
open CubicPath

variable {K : Type} [Field K] {n a b c x y z w : K}

private theorem zero_single (hn : ¬ ∃ t : K, n=t^3) (h : z^3=n*w^3) :
    z=0 ∧ w=0 := by
  by_cases hw : w=0
  · exact ⟨eq_zero_of_pow_eq_zero (by simpa [hw] using h : z^3=0),hw⟩
  · exact (hn ⟨z/w,by rw [div_pow,h,mul_div_cancel_right₀ _ (pow_ne_zero 3 hw)]⟩).elim

theorem zero_pair (hn : ¬ ∃ t : K, n=t^3) (ha : a≠0) (h : a^3+b^3+c^3=0)
    (h1 : b^2*y+c^2*z=0) (h2 : b*y^2+c*z^2=0) (h3 : y^3+z^3=n*w^3) :
    y=0 ∧ z=0 ∧ w=0 := by
  by_cases hy : y=0
  · exact ⟨hy,zero_single hn (by simpa [hy] using h3)⟩
  by_cases hz : z=0
  · exact (hy (zero_single hn (by simpa [hz] using h3 : y^3=n*w^3)).1).elim
  have hb : b≠0 := by
    intro hb
    have hc : c=0 := eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp (by simpa [hb] using h1 : c^2*z=0)).resolve_right hz)
    exact ha (eq_zero_of_pow_eq_zero (by simpa [hb,hc] using h : a^3=0))
  have e : b*z-c*y=0 := by
    apply (mul_eq_zero.mp (show (b*y)*(b*z-c*y)=0 from ?_)).resolve_left (mul_ne_zero hb hy)
    linear_combination z*h1-c*h2
  exfalso
  apply ha
  apply eq_zero_of_pow_eq_zero (n:=3)
  apply (mul_eq_zero.mp (show y*a^3=0 from ?_)).resolve_left hy
  linear_combination y*h-b*h1+c^2*e

theorem zero_mark {X Y : Point K} (hn : ¬ ∃ t : K, n=t^3)
    (hx : On n X) (hy : On n Y) (h0 : X 3=0) (h1 : mix n X Y=0) (h2 : mix n Y X=0)
    {i : Fin 4} (hi : X i≠0) (hj : Y i=0) : ∀ j, Y j=0 := by
  unfold On at hx hy
  unfold mix at h1 h2
  fin_cases i
  · change X 0≠0 at hi
    change Y 0=0 at hj
    simp only [h0,hj,zero_pow (by decide : 3≠0),zero_pow (by decide : 2≠0),
      mul_zero,zero_mul,sub_zero,zero_add] at hx hy h1 h2
    obtain ⟨h,k,l⟩ := zero_pair hn hi hx h1
      (by linear_combination h2) hy
    intro j
    fin_cases j <;> assumption
  · change X 1≠0 at hi
    change Y 1=0 at hj
    simp only [h0,hj,zero_pow (by decide : 3≠0),zero_pow (by decide : 2≠0),
      mul_zero,zero_mul,sub_zero,add_zero] at hx hy h1 h2
    obtain ⟨h,k,l⟩ := zero_pair (b:=X 0) (c:=X 2) hn hi
      (by linear_combination hx) h1 (by linear_combination h2) hy
    intro j
    fin_cases j <;> assumption
  · change X 2≠0 at hi
    change Y 2=0 at hj
    simp only [h0,hj,zero_pow (by decide : 3≠0),zero_pow (by decide : 2≠0),
      mul_zero,zero_mul,sub_zero,add_zero] at hx hy h1 h2
    obtain ⟨h,k,l⟩ := zero_pair (b:=X 0) (c:=X 1) hn hi
      (by linear_combination hx) h1 (by linear_combination h2) hy
    intro j
    fin_cases j <;> assumption
  · exact (hi h0).elim

#print axioms zero_pair
#print axioms zero_mark

end ThreeCubesResearch.ID.Radial
