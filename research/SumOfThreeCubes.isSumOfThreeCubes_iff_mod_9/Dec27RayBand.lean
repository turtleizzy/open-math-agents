import Dec27RayForm
import Dec27MxSupport

/-! A conic with two known points at the cutoff and a strict gap below it. -/
namespace ThreeCubesResearch.RayConic
open GUCone.Approx

structure Band (n s z q h : ℤ) : Prop where
  large : 4 ≤ q
  square : s=q^2
  unit : IsCoprime s 6
  level : n-z^3=s*h
  low : s^2 ≤ 4*h
  high : 2*h ≤ s^2

def Circle (n s z d t r : ℤ) : Prop :=
  s^2*(t^2+3*r^2)+4*(z^3+3-n)*d*t=12*s*d^2

variable {n s z q h d t r : ℤ}

theorem Band.size (b : Band n s z q h) : 16 ≤ s ∧ q ≤ s := by
  have := b.large
  rw [b.square]
  constructor <;> nlinarith

theorem Band.residue (b : Band n s z q h) (p : Circle n s z d t r) :
    s^2 ∣ d*(t-s*d) := by
  have h6 := b.unit
  have h2 := h6.of_isCoprime_of_dvd_right (by decide : (2:ℤ) ∣ 6)
  have h3 := h6.of_isCoprime_of_dvd_right (by decide : (3:ℤ) ∣ 6)
  have hi : IsCoprime s (z^3+3-n) :=
    coprime_mod (Int.modEq_iff_dvd.mpr ⟨h,by linear_combination b.level⟩) h3
  have hj : IsCoprime (s^2) (4*(z^3+3-n)) := by
    rw [show (4:ℤ)=2^2 by decide]
    exact (h2.pow_right.mul_right hi).pow_left
  apply hj.dvd_of_dvd_mul_left
  refine ⟨4*h*d^2-(t^2+3*r^2),?_⟩
  unfold Circle at p
  linear_combination p+4*s*d^2*b.level

theorem Band.window (b : Band n s z q h) (p : Circle n s z d t r)
    (hd : 0 < d) (hq : d ≤ q) : 0 ≤ t ∧ t < 2*s*d := by
  obtain ⟨hs,hq'⟩ := b.size
  have hp : 0 < s := by omega
  have hi : s^2*t^2 + 4*(z^3+3-n)*d*t ≤ 12*s*d^2 := by
    unfold Circle at p
    linarith only [p,sq_nonneg (s*r)]
  constructor
  · by_contra! ht
    have hh : 3*d+3 ≤ h := by nlinarith [b.low]
    have hg : 3*s*d < n-z^3-3 := by
      linarith only [mul_le_mul_of_nonneg_left hh hp.le,b.level,hs]
    have ha := mul_neg_of_neg_of_pos (show z^3+3-n < 0 by
      linarith only [hg,mul_pos hp hd]) hd
    have hu := mul_le_mul_of_nonpos_left (show t ≤ -1 by omega) ha.le
    linarith only [hu,hi,mul_lt_mul_of_pos_right hg hd,sq_nonneg (s*t)]
  · by_contra! ht
    have hv : 0 < t := lt_of_lt_of_le (by positivity) ht
    have hh : s^2*t+4*(z^3+3-n)*d ≥ 12*d := by
      linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg s),
        mul_le_mul_of_nonneg_left b.high (show 0 ≤ s*d by positivity),
        congrArg (fun u : ℤ => u*d) b.level]
    linarith only [hi,mul_le_mul_of_nonneg_right hh hv.le,
      mul_le_mul_of_nonneg_right ht hd.le,show 0 < s*d^2 by positivity]

#print axioms Band.window
#print axioms Band.residue
end ThreeCubesResearch.RayConic
