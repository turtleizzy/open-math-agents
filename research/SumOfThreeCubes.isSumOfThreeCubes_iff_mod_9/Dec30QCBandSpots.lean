import Dec30QCBandPlane

/-! Adjacent ranges of short vectors share a common flat window. -/
namespace ThreeCubesResearch.QC

namespace Band
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter
variable {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

structure Spot (T : ℕ → Vec) (S : Finset ℕ) (a q : ℕ) (v : Vec) : Prop where
  support : Supported S q
  low : a^2 < q
  high : q ≤ 2^(a^5)
  nz : v ≠ 0
  line : Seven.parallel q v (T q)
  tiny : ((a:ℤ)^2)^700000*sz v^3 ≤ (q:ℤ)^2

set_option exponentiation.threshold 710000 in
theorem Spot.size (e : Spot T S a q v) (h : 0 < a) : sz v^3 ≤ (q:ℤ)^2 := by
  have z := sz_pos e.nz
  have u : (1:ℤ) ≤ a := by exact_mod_cast h
  exact (le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (one_le_pow₀ u))).trans e.tiny

theorem adjacent (h : 32 ≤ a) (r : b ≤ a+1) : b^5 ≤ (a^2)^3 := by
  calc
    _ ≤ (2*a)^5 := Nat.pow_le_pow_left (by omega) _
    _ = 32*a^5 := by ring
    _ ≤ a*a^5 := Nat.mul_le_mul_right _ h
    _ = _ := by ring

set_option exponentiation.threshold 710000 in
theorem Spot.wave (e : Spot T S b q v) (h : 32 ≤ a) (l : a ≤ b) (u : b ≤ a+1) :
    Patch.Wave T (a^2) q v := by
  refine ⟨(Nat.pow_le_pow_left l _).trans_lt e.low,
    e.high.trans (pow_le_pow_right₀ (by decide) (adjacent h u)),e.line,?_⟩
  have z := sz_pos e.nz
  rw [Nat.cast_pow]
  have t : (a:ℤ) ≤ b := by exact_mod_cast l
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) t _) _) (by positivity)).trans e.tiny

theorem plane_fit (e : Spot T S a q v) (h : 0 < a) (k : 0 < K)
    (l : (q:ℤ) ≤ K*sz v) : (a:ℤ) < K^3 := by
  have u : (q:ℤ)^3 ≤ K^3*(q:ℤ)^2 := by
    have c := pow_le_pow_left₀ (by positivity) l 3
    rw [mul_pow] at c
    exact c.trans (mul_le_mul_of_nonneg_left (e.size h) (by positivity))
  have p := e.support.pos
  have r : (q:ℤ) ≤ K^3 := by
    rw [pow_succ'] at u
    exact le_of_mul_le_mul_right u (by positivity)
  apply lt_of_lt_of_le _ r
  exact_mod_cast (le_self_pow₀ h (by decide : (2:ℕ) ≠ 0)).trans_lt e.low

#print axioms Spot.wave
#print axioms plane_fit
end
end Band

end ThreeCubesResearch.QC
