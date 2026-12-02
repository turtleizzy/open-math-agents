import PrimeDenominatorForms

/-! A kernel-checkable exclusion certificate for the unit values of a
monotone binary cubic on a bounded range of parameter denominators. The
two endpoints of an interval have determinant one. Every fraction strictly
between them has denominator at least the sum of their denominators. -/

namespace ThreeCubesResearch.FareyThue

open PrimeDenominatorForms BinaryTangent

def univariate (a b c d : ℤ) (x : ℚ) := cubic (a:ℚ) b c d x 1

theorem monotone {a b c d : ℤ} (ha : 0 < a) (h : b^2 < 3*a*c) : Monotone (univariate a b c d) := by
  intro x y hxy
  have ha' : (0:ℚ) < a := by exact_mod_cast ha
  have h' : (b:ℚ)^2 < 3*(a:ℚ)*c := by exact_mod_cast h
  let q := (a:ℚ)*(x^2+x*y+y^2)+(b:ℚ)*(x+y)+c
  have eqn : 12*(a:ℚ)*q=(3*(a:ℚ)*(x+y)+2*b)^2+3*((a:ℚ)*(x-y))^2+4*(3*(a:ℚ)*c-(b:ℚ)^2) := by
    dsimp [q]; ring
  have hq : 0 ≤ q := nonneg_of_mul_nonneg_right (a:=12*(a:ℚ)) (by rw [eqn]; positivity) (by positivity)
  have hprod := mul_nonneg (sub_nonneg.2 hxy) hq
  simp only [univariate,cubic,one_pow,mul_one]
  dsimp only [q] at hprod
  linarith only [show (y-x)*((a:ℚ)*(x^2+x*y+y^2)+b*(x+y)+c)=
    ((a:ℚ)*y^3+b*y^2+c*y+d)-((a:ℚ)*x^3+b*x^2+c*x+d) by ring,hprod]

theorem dehom (a b c d x y : ℤ) (hy : y≠0) :
    univariate a b c d ((x:ℚ)/y)=(form a b c d x y:ℚ)/(y:ℚ)^3 := by
  have hy' : (y:ℚ)≠0 := by exact_mod_cast hy
  simp only [univariate,cubic,form,one_pow,mul_one,Int.cast_add,Int.cast_pow,Int.cast_mul]
  field_simp

/-- A unit value lying below a negative endpoint must have denominator
smaller than that endpoint. The positive version follows by the same scaling. -/
private theorem lower {a b c d l m x y : ℤ} (hf : Monotone (univariate a b c d))
    (hm : 0 < m) (hy : m ≤ y) (hl : form a b c d l m≤ -2)
    (hxy : -1 ≤ form a b c d x y) : l*y < m*x := by
  by_contra! e
  have hy' : 0 < y := lt_of_lt_of_le hm hy
  have hr : (x:ℚ)/y ≤ (l:ℚ)/m := (div_le_div_iff₀ (by exact_mod_cast hy') (by exact_mod_cast hm)).2
    (by exact_mod_cast (show x*m ≤ l*y by linarith only [e,mul_comm x m]))
  have hv := hf hr
  rw [dehom _ _ _ _ _ _ hy'.ne',dehom _ _ _ _ _ _ hm.ne'] at hv
  have cross := (div_le_div_iff₀ (pow_pos (by exact_mod_cast hy') 3) (pow_pos (by exact_mod_cast hm) 3)).1 hv
  have hz : form a b c d x y*m^3 ≤ form a b c d l m*y^3 := by exact_mod_cast cross
  have hm3 : 0 < m^3 := pow_pos hm _
  have hy3 : m^3 ≤ y^3 := pow_le_pow_left₀ hm.le hy _
  linarith only [hz,mul_le_mul_of_nonneg_right hxy hm3.le,
    mul_le_mul_of_nonneg_right hl (pow_nonneg hy'.le 3),hy3,hm3]

private theorem upper {a b c d r m x y : ℤ} (hf : Monotone (univariate a b c d))
    (hm : 0 < m) (hy : m ≤ y) (hr : 2 ≤ form a b c d r m)
    (hxy : form a b c d x y ≤ 1) : m*x < r*y := by
  by_contra! e
  have hy' : 0 < y := lt_of_lt_of_le hm hy
  have he : (r:ℚ)/m ≤ (x:ℚ)/y := (div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hy')).2
    (by exact_mod_cast (show r*y ≤ x*m by linarith only [e,mul_comm x m]))
  have hv := hf he
  rw [dehom _ _ _ _ _ _ hm.ne',dehom _ _ _ _ _ _ hy'.ne'] at hv
  have cross := (div_le_div_iff₀ (pow_pos (by exact_mod_cast hm) 3) (pow_pos (by exact_mod_cast hy') 3)).1 hv
  have hz : form a b c d r m*y^3 ≤ form a b c d x y*m^3 := by exact_mod_cast cross
  have hm3 : 0 < m^3 := pow_pos hm _
  have hy3 : m^3 ≤ y^3 := pow_le_pow_left₀ hm.le hy _
  linarith only [hz,mul_le_mul_of_nonneg_right hxy hm3.le,
    mul_le_mul_of_nonneg_right hr (pow_nonneg hy'.le 3),hy3,hm3]

def check (a b c d bound : ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, _, _, _, _ => false
  | fuel+1, l, m, r, s =>
    if bound < m+s then true
    else if form a b c d (l+r) (m+s)≤ -2 then check a b c d bound fuel (l+r) (m+s) r s
    else if 2 ≤ form a b c d (l+r) (m+s) then check a b c d bound fuel l m (l+r) (m+s)
    else false

theorem sound {a b c d N : ℤ} (hf : Monotone (univariate a b c d))
    (fuel : ℕ) {l m r s x y : ℤ} (hm : 0 < m) (hs : 0 < s) (det : m*r-l*s=1)
    (hl : l*y < m*x) (hr : s*x < r*y) (hy : y ≤ N)
    (test : check a b c d N fuel l m r s=true) :
    ¬(-1 ≤ form a b c d x y ∧ form a b c d x y ≤ 1) := by
  intro huv
  induction fuel generalizing l m r s with
  | zero => contradiction
  | succ fuel ih =>
    have e : y=s*(m*x-l*y)+m*(r*y-s*x) := by linear_combination -y*det
    have al : 1 ≤ m*x-l*y := by omega
    have ar : 1 ≤ r*y-s*x := by omega
    have hden : m+s ≤ y := by
      linarith only [e,mul_le_mul_of_nonneg_left al hs.le,mul_le_mul_of_nonneg_left ar hm.le]
    simp only [check,if_neg (show ¬N < m+s by omega)] at test
    split at test
    · rename_i h
      exact ih (by omega) hs (by linear_combination det) (lower hf (by omega) hden h huv.1) hr test
    split at test
    · rename_i h
      exact ih hm (by omega) (by linear_combination det) hl (upper hf (by omega) hden h huv.2) test
    contradiction

theorem excludes {a b c d N : ℤ} (hf : Monotone (univariate a b c d))
    (fuel : ℕ) (l : ℤ) (hl : form a b c d l 1≤ -2)
    (hr : 2 ≤ form a b c d (l+1) 1) (test : check a b c d N fuel l 1 (l+1) 1=true)
    (x y : ℤ) (hy : 0 < y) (hN : y ≤ N) :
    ¬(-1 ≤ form a b c d x y ∧ form a b c d x y ≤ 1) := by
  intro h
  exact sound hf fuel (by decide : (0:ℤ) < 1) (by decide : (0:ℤ) < 1) (by ring)
    (lower hf (by decide) (by omega) hl h.1) (upper hf (by decide) (by omega) hr h.2) hN test h

end ThreeCubesResearch.FareyThue
