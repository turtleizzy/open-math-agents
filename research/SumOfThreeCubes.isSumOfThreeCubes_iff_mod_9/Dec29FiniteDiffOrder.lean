import Dec29FiniteDiffLeading
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.ZMod.Basic

/-! The coefficient in the leading term cannot vanish modulo a sufficiently high power of three. -/
namespace ThreeCubesResearch.FiniteDiff

theorem oddFactors_dvd (k : ℕ) : oddFactors (k+1) ∣ ((2*k).factorial : ℤ) := by
  induction k with
  | zero => simp [oddFactors]
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    rw [oddFactors,show 2*(k+1)=2*k+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    rw [ht]
    exact ⟨-(2*k+2)*t,by ring⟩

lemma not_dvd {d l : ℕ} (hd : 2*d < l) : ¬ (3:ℤ)^l ∣ oddFactors d := by
  intro h
  have he : (3:ℕ)^l ∣ (2*d).factorial := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    apply dvd_trans h
    cases d with
    | zero => simp [oddFactors]
    | succ k =>
      exact dvd_trans (oddFactors_dvd k)
        (Int.natCast_dvd_natCast.mpr (Nat.factorial_dvd_factorial (by omega)))
  have hh := (padicValNat_dvd_iff_le (p:=3) (Nat.factorial_ne_zero (2*d))).mp he
  exact hd.not_ge (hh.trans (padicValNat_factorial_le _ _))

variable {d l : ℕ}

lemma unit_cast (t : ℤ) (h : ¬ (3:ℤ) ∣ t) (k : ℕ) :
    IsUnit (t:ZMod (3^k)) := by
  have hh : ¬ (3:ℕ) ∣ t.natAbs := by
    simpa using mt (Int.natAbs_dvd_natAbs (a:=3) (b:=t)).mp h
  have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr hh).symm
  have hg := (ZMod.isUnit_iff_coprime t.natAbs (3^k)).mpr (hc.pow_right k)
  rw [←Int.cast_natCast,Int.natCast_natAbs] at hg
  rcases le_total 0 t with p|p
  · rwa [abs_of_nonneg p] at hg
  rw [abs_of_nonpos p,Int.cast_neg,←neg_one_mul] at hg
  exact (IsUnit.mul_iff.mp hg).2

theorem coeff (hd : 2*d < l) :
    (oddFactors d : ZMod (3^(l*(d+1)))) * (3^l : ZMod (3^(l*(d+1))))^d ≠ 0 := by
  intro h
  let w : ℤ := oddFactors d * ((3:ℤ)^l)^d
  have he : (3:ℤ)^(l*(d+1)) ∣ w := by
    have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd w (3^(l*(d+1)))).mp (by
      unfold w
      push_cast at h ⊢
      exact h)
    simpa using hv
  rw [pow_mul,pow_succ,mul_comm] at he
  unfold w at he
  exact not_dvd hd ((mul_dvd_mul_iff_right (by positivity : ((3:ℤ)^l)^d ≠ 0)).mp he)

#print axioms unit_cast
#print axioms coeff

end ThreeCubesResearch.FiniteDiff
