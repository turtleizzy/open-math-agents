import Dec27IDEisenPair

/-! The sextic in the imaginary coefficient of an Eisenstein row
    is a square plus a quadratic remainder. -/
namespace ThreeCubesResearch.IDEisenPair

private theorem sq_diff {a b r : ℤ} (h : b^2=a^2+r) (hr : r≠0) : |a| ≤ |r| := by
  have he : r=(b+a)*(b-a) := by linear_combination -h
  have hp := Int.le_of_dvd (abs_pos.mpr hr)
    ((abs_dvd_abs ..).mpr (show b+a∣r from ⟨_,he⟩))
  have hm := Int.le_of_dvd (abs_pos.mpr hr)
    ((abs_dvd_abs ..).mpr (show b-a∣r from ⟨_,by rw [he,mul_comm]⟩))
  have hh := abs_sub (b+a) (b-a)
  rw [show b+a-(b-a)=2*a by ring,abs_mul] at hh
  norm_num at hh
  omega

private theorem size {M W R : ℤ} (hm : 1≤M) (hw : 1≤W) (hr : 0≤R)
    (h : 2*W^3 ≤ 27*M^2*(M^2*W^2+4*M^4+8*R*W)+9*M^2*W+4*R) :
    W^2 ≤ 300*M^8+220*M^2*R := by
  have h1 : 1 ≤ M^2 := by nlinarith
  have h2 : M^2 ≤ M^8 := pow_le_pow_right₀ hm (by decide : 2≤(8:ℕ))
  have h3 : M^6 ≤ M^8 := pow_le_pow_right₀ hm (by decide : 6≤(8:ℕ))
  have h4 : 27*M^4*W ≤ W^2+183*M^8 := by
    nlinarith only [sq_nonneg (2*W-27*M^4),show 0≤M^8 by positivity]
  have h5 : M^6 ≤ M^8*W := h3.trans (le_mul_of_one_le_right (by positivity) hw)
  have h6 : R ≤ M^2*R*W :=
    (le_mul_of_one_le_left hr h1).trans (le_mul_of_one_le_right (by positivity) hw)
  apply le_of_mul_le_mul_right _ (show 0<W by omega)
  nlinarith only [h, mul_le_mul_of_nonneg_right h2 (by omega : 0≤W),
    mul_le_mul_of_nonneg_right h4 (by omega : 0≤W),h5,h6]

theorem gap {w m E B : ℤ} (hm : m≠0)
    (h : B^2=(2*w^3+9*m^2*w+4*E)^2+27*m^2*(m^2*w^2+4*m^4-8*E*w)) :
    w^2 ≤ 300*m^8+220*m^2*|E| := by
  by_cases hw : w=0
  · rw [hw]
    norm_num
    positivity
  by_cases hz : 27*m^2*(m^2*w^2+4*m^4-8*E*w)=0
  · have he : m^2*w^2+4*m^4-8*E*w=0 :=
      (mul_eq_zero.mp hz).resolve_left (by positivity)
    have hd : w∣4*m^4 := ⟨8*E-m^2*w,by linear_combination he⟩
    have hl := Int.le_of_dvd (abs_pos.mpr (by positivity : 4*m^4≠0))
      ((abs_dvd_abs ..).mpr hd)
    have hl2 := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs,sq_abs] at hl2
    nlinarith only [hl2, show 0 ≤ m^8 by positivity,
      show 0 ≤ m^2*|E| by positivity]
  have ha := sq_diff h hz
  have hb := abs_sub (m^2*w^2+4*m^4) (8*E*w)
  have hc := abs_sub (2*w^3+9*m^2*w+4*E) (9*m^2*w+4*E)
  rw [show 2*w^3+9*m^2*w+4*E-(9*m^2*w+4*E)=2*w^3 by ring] at hc
  have hd := abs_add_le (9*m^2*w) (4*E)
  have hr := abs_add_le (m^2*w^2) (4*m^4)
  rw [abs_mul] at ha
  have ht := ha.trans (mul_le_mul_of_nonneg_left
    (hb.trans (add_le_add_left hr _)) (abs_nonneg _))
  have hu := hc.trans (add_le_add ht hd)
  simp only [abs_mul,abs_pow,← add_assoc,show |(2:ℤ)|=2 by decide,
    show |(4:ℤ)|=4 by decide,show |(8:ℤ)|=8 by decide,
    show |(9:ℤ)|=9 by decide,show |(27:ℤ)|=27 by decide] at hu
  have hW := abs_pos.mpr hw
  have hM := abs_pos.mpr hm
  have hh := size (M:=|m|) (W:=|w|) (R:=|E|) (by omega) (by omega) (abs_nonneg _) hu
  simpa only [sq_abs,show |m|^8=m^8 from (by rw [show 8=2*4 by decide,pow_mul,pow_mul,sq_abs])] using hh

theorem Row.height {n m s p d w : ℤ} (h : Row n m s p d w) (hm : m≠0) :
    w^2 ≤ 300*m^8+220*m^2*|s^3-4*n| := by
  obtain ⟨_,hB⟩ := h.square
  exact gap hm hB

#print axioms gap
#print axioms Row.height

end ThreeCubesResearch.IDEisenPair
