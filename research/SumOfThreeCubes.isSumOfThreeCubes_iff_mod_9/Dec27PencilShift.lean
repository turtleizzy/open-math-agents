import Dec27PencilRoot

/-! Tangencies above the origin and infinity give only the repeated-coordinate case
in the large integer range. All ordinates are written with denominators cleared. -/
namespace ThreeCubesResearch.QuarticPencil

def main (n U y k s : ℤ) := s*L U y k s-3*n
def shiftX (n U y k s : ℤ) := 2*s*(U^2-6*U*y+12*y^2+8*k)-18*n
def shiftY (U y k s : ℤ) := 2*s*(k-3*y^2-3*U*y-U^2)

variable {n U y k s : ℤ}

theorem estimates (hr : Row n U y k s) :
    3*s*|n| < U*main n U y k s ∧ 0 < shiftX n U y k s := by
  obtain ⟨hn,_,hu,hy,_,hs,hk⟩ := hr
  have hn' := Int.one_le_abs hn
  have h1 : |n| ≤ n^2 := by nlinarith [sq_abs n]
  have hs' : 1 < s := by linarith
  have hu' : U*y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu.le hy
  have hk' : 8*|n| < k := by
    have h2 := pow_le_pow_left₀ (show 0 ≤ s by omega) (show s ≤ s-y by omega) 2
    nlinarith only [hs,hk,h1,hs',h2]
  have h0 : 3*s*|n| < main n U y k s := by
    have hl : 24*|n| < L U y k s := by
      unfold L
      linarith only [hk',hu',sq_nonneg y,mul_pos hu (show 0<s by omega)]
    unfold main
    linarith only [le_abs_self n,mul_lt_mul_of_pos_left hl (show 0<s by omega),
      mul_lt_mul_of_pos_right hs' (abs_pos.mpr hn),abs_nonneg n]
  constructor
  · exact h0.trans_le (le_mul_of_one_le_left (by
      linarith only [h0,mul_pos (show 0<s by omega) (abs_pos.mpr hn)]) hu)
  · have hb : 64*|n| < U^2-6*U*y+12*y^2+8*k := by
      linarith only [hk',sq_nonneg U,hu',sq_nonneg y]
    unfold shiftX
    linarith only [mul_lt_mul_of_pos_left hb (show 0<s by omega),
      le_abs_self n,mul_lt_mul_of_pos_right hs' (abs_pos.mpr hn),abs_nonneg n]

theorem shifts (n U y k s : ℤ) :
    shiftX n U y k s+shiftY U y k s+6*U*s^2=6*main n U y k s := by
  unfold shiftX shiftY main L
  ring

theorem scaled {a b w : ℤ} (ha : a≠0) (hw : w^2=a^2*b) : IsSquare b := by
  obtain ⟨m,hm⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (show a^2 ∣ w^2 from ⟨_,hw⟩)
  rw [hm,mul_pow] at hw
  exact ⟨m,(mul_left_cancel₀ (pow_ne_zero 2 ha) hw.symm).trans (sq m)⟩

theorem on_square (hr : Row n U y k s) (hw : IsSquare (value n U y k s)) :
    value n U y k s=main n U y k s^2 ∧ 0 < shiftY U y k s := by
  obtain ⟨hn,he,hu,hy,hx,hs,hk⟩ := hr
  have h := (criterion he hn hu hy hs (by omega)).mpr ⟨hk,hw⟩
  have hh := (mul_eq_zero.mp ((result he s).symm.trans
    (sub_eq_zero.mpr h))).resolve_left hu.ne'
  constructor
  · unfold value main
    rw [hh]; ring
  · have hsp : 0 < s := by omega
    have h1 : k-3*y^2-3*U*y-U^2 > 0 := by
      unfold H at hh
      linarith only [hh,mul_nonneg hsp.le (sub_nonneg.mpr hx),
        mul_neg_of_neg_of_pos (show y<0 by
          by_contra h0
          have hy0 : y=0 := by omega
          subst y
          simp at he hk
          have : n ≥ k := by
            rw [he]
            exact le_mul_of_one_le_left ((sq_nonneg s).trans hk) hu
          nlinarith only [hs,hsp,hk,this,sq_nonneg (s-1),sq_nonneg (n-1)]) hsp]
    unfold shiftY
    exact mul_pos (by omega) h1

#print axioms estimates
#print axioms on_square

end ThreeCubesResearch.QuarticPencil
