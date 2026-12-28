import Dec28BalanceProgress
import Dec27CRWhole

/-! Normalizing a large completely split difference from a cube. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid CRSplit

variable {n k C D e : ℤ}

structure Frame (n k C D e : ℤ) : Prop where
  c : e*C=k^4+8*n*k
  d : e*D=4*(k^3-n)
  pos : 0<e
  big : 80*(|n| +2)<k
  split : Split (k^3-n)
  cop : IsCoprime (k^3-n) k

theorem Frame.ratio (f : Frame n k C D e) :
    0<D ∧ (|n| +2)*D<C := by
  have h := f.big
  have h₁ := le_abs_self n
  have h₂ := neg_le_abs n
  have hp : 1 ≤ k := by omega
  have h3 : k≤k^3 := by
    simpa using pow_le_pow_right₀ hp (by decide : 1≤3)
  have p : 0<k^3-n := by omega
  have ne := f.pos
  have dp : 0<D := pos_of_mul_pos_right (by rw [f.d];omega : 0<e*D) ne.le
  have hr : k^3-n ≤ 2*k^3 := by omega
  have u := mul_le_mul_of_nonneg_left hr (by positivity : 0≤ |n| +2)
  have v := mul_le_mul_of_nonneg_right h.le (by positivity : 0≤k^3)
  have w := mul_le_mul_of_nonneg_right (show -k^3≤80*n by omega) (by omega : 0≤k)
  refine ⟨dp,?_⟩
  apply lt_of_mul_lt_mul_left _ ne.le
  rw [mul_left_comm e,f.d,f.c]
  linarith only [u,v,w,show 0<k^4 by positivity]

theorem Frame.bounds (f : Frame n k C D e) :
    0<C ∧ C^2<W n C D ∧ 0<A n C D := by
  obtain ⟨dp,l⟩ := f.ratio
  have m := mul_nonneg (abs_nonneg n) dp.le
  have cc : D<C := by linarith
  have cp := dp.trans cc
  have u := mul_lt_mul_of_pos_right l (sq_pos_of_pos cp)
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le cc.le 2) m
  have v := mul_le_mul_of_nonneg_right (le_abs_self n) (show 0≤D^3 by positivity)
  have w := mul_le_mul_of_nonneg_right (neg_le_abs n) (show 0≤D^3 by positivity)
  have t := mul_le_mul_of_nonneg_right (show 1≤D by omega) (sq_nonneg C)
  unfold W A
  exact ⟨cp,by linarith only [u,g,v,t,sq_nonneg C],by linarith only [u,g,w,t,sq_nonneg C]⟩

#print axioms Frame.bounds

end ThreeCubesResearch.CubicBalance
