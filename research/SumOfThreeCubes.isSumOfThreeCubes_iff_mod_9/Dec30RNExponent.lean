import Dec30RNSpot
import Dec30QCDrawBatch

/-! Matching an integral cutoff to a power of the modulus. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}


variable {U k : ℕ} {r t Q : ℤ}

theorem two_thirds (p : 0 < q) : ((q:ℝ)^(2/3:ℝ))^3 = (q:ℝ)^2 := by
  rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ q)]
  norm_num

theorem exponent (u : 16 ≤ U) (p : 1 < q) (s : Spot U q k) :
    ∃ β : ℝ, Range q β ∧ (cutoff β q:ℤ) = (k:ℤ)^2 ∧
      (q:ℝ)^(2/3:ℝ) ≤ (32*U)*(q:ℝ)^β := by
  have hp : 1 < (q:ℝ) := by exact_mod_cast p
  have kp := s.kp
  have up : 0 < U := by omega
  have h : 1 ≤ (k:ℝ) := by exact_mod_cast kp
  let β := Real.logb (q:ℝ) ((k:ℝ)^2)
  have r : (q:ℝ)^β = (k:ℝ)^2 := Real.rpow_logb (by positivity) hp.ne' (by positivity)
  have t : 0 ≤ β := Real.logb_nonneg hp (one_le_pow₀ h)
  have l : (k:ℝ)^3 ≤ q := by
    exact_mod_cast (Nat.le_mul_of_pos_left (k^3) (show 0 < 4*U by positivity)).trans s.lo
  have z : β ≤ 2/3 := by
    apply (Real.rpow_le_rpow_left_iff hp).mp
    rw [r]
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [two_thirds (by omega)]
    exact (show ((k:ℝ)^2)^3 = ((k:ℝ)^3)^2 by ring).le.trans (pow_le_pow_left₀ (by positivity) l 2)
  refine ⟨β,extent t (by linarith) (by omega),?_,?_⟩
  · rw [cutoff,r,←Nat.cast_pow,Nat.floor_natCast,Nat.cast_pow]
  rw [r]
  have e : (q:ℝ) ≤ 32*U*(k:ℝ)^3 := by exact_mod_cast s.hi
  have f : (1:ℝ) ≤ 32*U := by exact_mod_cast (show 1 ≤ 32*U by omega)
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [two_thirds (by omega)]
  exact (pow_le_pow_left₀ (by positivity) e 2).trans
    ((le_mul_of_one_le_left (by positivity) f).trans_eq (by ring))

#print axioms exponent

end
end ThreeCubesResearch.RN
