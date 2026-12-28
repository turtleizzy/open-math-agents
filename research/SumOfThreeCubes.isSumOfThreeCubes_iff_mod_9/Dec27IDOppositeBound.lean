import Dec27IDOppositeScale

/-! Finite alternatives for a bounded denominator. -/
namespace ThreeCubesResearch.ID.Opposite.Height

variable {n a b s D T : ℤ}

theorem Row.square (h : Row n a b s D) (hn : a^3+8*b^3*n≠0)
    (ha : |a|≤T) (ht : |n|≤T) (hT : 1≤T) (hs : 24*T≤|s|) :
    |D|^2≤2016*T^5*|s| := by
  have h1 := h.size hn ha ht hT
  have h2 := h.balance ha ht hT hs
  have h3 := pow_le_pow_left₀ (show 0≤|b| * |D| by positivity) h2 2
  have h4 := mul_le_mul_of_nonneg_left h1 (show 0≤T^2*|s| by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos (abs_pos.mpr h.bne) 2)
  linarith only [h3,h4]

theorem Row.product (h : Row n a b s D) (hn : a^3+8*b^3*n≠0)
    (ha : |a|≤T) (ht : |n|≤T) (hT : 1≤T) (hs : 24*T≤|s|) :
    |K a b s D*D|≤2160*T^6 := by
  have h1 := h.square hn ha ht hT hs
  have h2 := h.balance ha ht hT hs
  have h3 : |s| * |K a b s D*D| ≤ |a| * |D|^2+12*|n| * (|b| * |D|) := by
    rw [←abs_mul,←mul_assoc,h.first,add_mul]
    have h' := abs_add_le (a*D*D) (12*b*n*D)
    refine h'.trans (le_of_eq ?_)
    simp only [abs_mul,abs_of_pos (by decide : (0:ℤ)<12)]
    ring
  have h4 : |a| * |D|^2 ≤ T*(2016*T^5*|s|) := by gcongr
  have h5 : 12*|n| * (|b| * |D|) ≤ 12*T*(12*T*|s|) := by gcongr
  have h6 := mul_le_mul_of_nonneg_right
    (show T^2≤T^6 by exact pow_le_pow_right₀ hT (by decide)) (abs_nonneg s)
  apply le_of_mul_le_mul_left _ (show 0 < |s| by omega)
  linarith only [h3,h4,h5,h6]

theorem Row.exception (h : Row n a b s D) (ha : a≠0)
    (hk : K a b s D*D=36*a*n) : D^3= -216*n^2 := by
  have hi := h.second
  rw [hk,sub_self,mul_zero] at hi
  apply mul_left_cancel₀ ha
  linear_combination -D*hi-6*n*hk

theorem Row.bound (h : Row n a b s D) (hn : a^3+8*b^3*n≠0) (ha0 : a≠0)
    (ha : |a|≤T) (ht : |n|≤T) (hT : 1≤T)
    (hk : K a b s D≠0) (hc : D^3≠ -216*n^2) :
    |s|≤32659200*T^13 := by
  by_cases hs : 24*T≤|s|
  · have hp := h.product hn ha ht hT hs
    rw [abs_mul] at hp
    have hk1 := abs_pos.mpr hk
    have hd1 := abs_pos.mpr h.dne
    have hk2 : |K a b s D|≤2160*T^6 := by nlinarith
    have hd2 : |D|≤2160*T^6 := by nlinarith
    have hke : 1≤|K a b s D*D-36*a*n| := by
      have hx := abs_pos.mpr (sub_ne_zero.mpr (fun e => hc (h.exception ha0 e)))
      omega
    have h1 : |s|≤|a| * |D|^2+6*|n| * |K a b s D| := by
      have hi := mul_le_mul_of_nonneg_left hke (abs_nonneg s)
      rw [mul_one,←abs_mul,h.second] at hi
      refine hi.trans ((abs_add_le _ _).trans (le_of_eq ?_))
      simp only [abs_mul,abs_pow,abs_of_pos (by decide : (0:ℤ)<6)]
    have h2 : |a| * |D|^2≤T*(2160*T^6)^2 := by gcongr
    have hm : 2160*T^6≤(2160*T^6)^2 := by
      exact le_self_pow₀ (by have := one_le_pow₀ (n:=6) hT;omega) (by decide : (2:ℕ)≠0)
    have h3 : 6*|n| * |K a b s D|≤6*T*(2160*T^6)^2 := by
      have h' := hk2.trans hm
      gcongr
    linarith only [h1,h2,h3]
  have := le_self_pow₀ hT (by decide : (13:ℕ)≠0)
  omega

#print axioms Row.square
#print axioms Row.product
#print axioms Row.exception
#print axioms Row.bound

end ThreeCubesResearch.ID.Opposite.Height
