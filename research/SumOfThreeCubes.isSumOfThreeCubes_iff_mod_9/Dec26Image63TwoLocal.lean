import Dec26Image63Half
import Mathlib.Data.Rat.Lemmas

/-! Nonzero local classes give simultaneous denominator bounds on the same
pair. At the dyadic place clear the possible single factor of two. -/
namespace ThreeCubesResearch.LocalHalf

variable {D n z : ℤ} {x y : ℚ} {q : ℕ} [Fact q.Prime]

theorem same_den (e : x^3+y^3=D) : x.den=y.den := by
  apply Nat.pow_left_injective (by decide : (3:ℕ) ≠ 0)
  have he : x^3=((D:ℤ):ℚ)-y^3 := eq_sub_iff_add_eq.mpr e
  simpa only [Rat.intCast_sub_den,Rat.den_pow] using congrArg Rat.den he

theorem clears_two (x : ℚ) (h : ¬4∣x.den) : ¬2∣(2*x).den := by
  have hh := Rat.den_mul_den_eq_den_mul_gcd (2:ℚ) x
  rw [show (2:ℚ).den=1 by decide,one_mul,show (2:ℚ).num=2 by decide,Int.natAbs_mul,
    show (2:ℤ).natAbs=2 by decide] at hh
  intro d
  have dx : 2∣x.den := hh.symm ▸ dvd_mul_of_dvd_left d _
  have dg := Nat.dvd_gcd (dvd_mul_right 2 x.num.natAbs) dx
  exact h (hh.symm ▸ mul_dvd_mul d dg)

theorem simultaneous (nq : q≠2) (e : x^3+y^3=D)
    (t : ¬Tangent (D:ℚ_[2]) (x:ℚ_[2]) (y:ℚ_[2]))
    (u : ¬Tangent (D:ℚ_[q]) (x:ℚ_[q]) (y:ℚ_[q])) :
    ¬2∣(2*x).den ∧ ¬2∣(2*y).den ∧ ¬q∣(2*x).den ∧ ¬q∣(2*y).den := by
  have den := same_den e
  have h : ¬4∣x.den := fun h => t (local_half e (by omega) (fun _ => h))
  have k : ¬q∣x.den := fun h => u (local_half e h (fun hq => (nq hq).elim))
  have div (r : ℚ) : (2*r).den∣r.den := by simpa using Rat.mul_den_dvd 2 r
  exact ⟨clears_two x h,clears_two y (den ▸ h),
    fun d => k (dvd_trans d (div x)),fun d => k (den ▸ dvd_trans d (div y))⟩

theorem scaled_coordinate (nq : q≠2) (e : x^3+y^3=D)
    (h : n-z^3=8*D ∨ n-z^3= -(8*D))
    (t : ¬Tangent (D:ℚ_[2]) (x:ℚ_[2]) (y:ℚ_[2]))
    (u : ¬Tangent (D:ℚ_[q]) (x:ℚ_[q]) (y:ℚ_[q])) :
    ∃ a b : ℚ, a^3+b^3+(z:ℚ)^3=n ∧ ¬2∣a.den ∧ ¬2∣b.den ∧ ¬q∣a.den ∧ ¬q∣b.den := by
  have ht := simultaneous nq e t u
  rcases h with h|h
  · have he : (n:ℚ)-z^3=8*D := by exact_mod_cast h
    exact ⟨2*x,2*y,by linear_combination 8*e-he,ht⟩
  · have he : (n:ℚ)-z^3= -(8*D) := by exact_mod_cast h
    exact ⟨-(2*x),-(2*y),by linear_combination -8*e-he,by simpa using ht⟩

end ThreeCubesResearch.LocalHalf
