import Dec30NXCarry

/-! Lower bounds for the square center and the positive displacement. -/

namespace ThreeCubesResearch.NX
open ICN

set_option maxHeartbeats 2000000

namespace Exchange

variable {n t B w r A : ℤ}

theorem Data.basis (h : Data n B t w r A) :
    9≤t ∧ 64≤B ∧ 1≤w ∧ t^3 ≤ 12*w ∧ 1≤r ∧ B^3*t^2 ≤ 2*r := by
  have g := h.ht
  have no := h.hn
  have b := h.hB
  have q := h.large.square
  rw [abs_of_pos (show 0<t by omega),abs_of_pos b] at q
  have i : 9≤t := by omega
  have k : 64≤B := by nlinarith
  have t3 : t≤t^3 := le_self_pow₀ (by omega) (by decide)
  have hw := h.hw
  have wp : 1≤w := by omega
  have b3 : 1≤B^3 := one_le_pow₀ (by omega)
  have f : B^3*t^2 ≤ 2*r := by
    apply le_of_mul_le_mul_left _ (show 0<t by omega)
    have sub : B^3*(t^3+4) ≤ B^3*(18*w) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    linear_combination sub + 4*b3 - 2*h.hr
  have : 0<B^3*t^2 := by positivity
  exact ⟨i,k,wp,by omega,by omega,f⟩

theorem Data.lower (h : Data n B t w r A) :
    B^8*t^9 ≤ 96*A ∧ t ≤ A := by
  obtain ⟨i,k,wp,tw,rp,s⟩ := h.basis
  have b3 : 2≤B^3 := by
    have f := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 64) k 3
    norm_num at f
    omega
  have rt : t ≤ r := by nlinarith [mul_le_mul_of_nonneg_right b3 (sq_nonneg t)]
  have rt2 : t ≤ w*r^2 := by nlinarith [mul_le_mul_of_nonneg_right wp (sq_nonneg r)]
  have q : w*r^3 ≤ B*A := by
    rw [h.ha]
    nlinarith only [mul_le_mul_of_nonneg_left rt2 (show 0 ≤ r by omega)]
  have u := mul_le_mul tw (pow_le_pow_left₀ (by positivity) s 3)
    (by positivity) (by positivity)
  have g : B^8*t^9 ≤ 96*A := by
    apply le_of_mul_le_mul_left _ h.hB
    linear_combination u + 96*q
  have tt : t ≤ t^9 := le_self_pow₀ (by omega) (by decide)
  have bb : 96 ≤ B^8 := by
    have f := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 64) k 8
    norm_num at f
    omega
  exact ⟨g,by linarith only [g,mul_le_mul bb tt (by omega) (by positivity)]⟩

theorem Data.upper (h : Data n B t w r A) :
    0 < c B w ∧ 0 < j B w ∧ j B w ≤ B*t^3 := by
  obtain ⟨i,k,wp,_⟩ := h.basis
  unfold c j
  have hw := h.hw
  have hn := h.hn
  refine ⟨by positivity,by positivity,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left (show 3*w≤t^3 by omega) h.hB.le]


theorem Data.narrow (h : Data n B t w r A) :
    (A-1)^2 < A^2-4*j B w ∧ A^2-4*j B w < A^2 := by
  obtain ⟨i,k,_⟩ := h.basis
  obtain ⟨lo,ta⟩ := h.lower
  obtain ⟨_,p,u⟩ := h.upper
  have g := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℤ)≤64) k 7)
    (pow_le_pow_left₀ (by norm_num : (0:ℤ)≤9) i 6) (by norm_num) (by positivity)
  have e : 576 ≤ B^7*t^6 := by norm_num at g;omega
  have f : 6*j B w ≤ A := by
    linarith only [u,lo,mul_le_mul_of_nonneg_right e (show 0≤B*t^3 by positivity)]
  constructor <;> linarith only [f,p]

#print axioms Data.narrow
#print axioms Data.basis
#print axioms Data.lower
#print axioms Data.upper

end Exchange

end ThreeCubesResearch.NX
