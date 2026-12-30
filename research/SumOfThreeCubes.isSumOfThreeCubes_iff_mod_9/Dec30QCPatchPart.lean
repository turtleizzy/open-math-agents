import Dec30QCPatchWeight

/-! Remove from a multiplier the entire part supported on excluded primes. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Finset
variable {Z X s i j k n d N r g q p a b M H : ℕ} {x y : ℝ} {c t u : ℤ}

def part (d r : ℕ) := Nat.gcd r (d^r)
def free (d r : ℕ) := r/part d r

theorem part_dvd (d r : ℕ) : part d r ∣ r := Nat.gcd_dvd_left _ _
theorem part_pos (d : ℕ) (hr : 0 < r) : 0 < part d r := Nat.pos_of_dvd_of_pos (part_dvd d _) hr
theorem split_eq (d r : ℕ) : free d r*part d r=r := Nat.div_mul_cancel (part_dvd d _)
theorem free_pos (d : ℕ) (hr : 0 < r) : 0 < free d r :=
  Nat.div_pos (Nat.le_of_dvd hr (part_dvd _ _)) (part_pos _ hr)
theorem free_dvd (d r : ℕ) : free d r ∣ r := ⟨part d r,(split_eq _ _).symm⟩

theorem at_part (hp : p.Prime) (hd : 0 < d) (hr : 0 < r) (h : p ∣ d) :
    (part d r).factorization p=r.factorization p := by
  have d1 : 1 ≤ d.factorization p :=
    (hp.pow_dvd_iff_le_factorization hd.ne').mp (by simpa)
  have u : r.factorization p ≤ r := Nat.factorization_le_of_le_pow
    ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hp.two_le _))
  unfold part
  rw [Nat.factorization_gcd hr.ne' (pow_pos hd _).ne',Nat.factorization_pow,
    Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul]
  exact min_eq_left (u.trans (Nat.le_mul_of_pos_right _ d1))

theorem part_zero (hd : 0 < d) (hr : 0 < r) (h : ¬ p ∣ d) :
    (part d r).factorization p=0 := by
  unfold part
  rw [Nat.factorization_gcd hr.ne' (pow_pos hd _).ne',Nat.factorization_pow,
    Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_eq_zero_of_not_dvd h]
  simp

theorem free_coprime (hd : 0 < d) (hr : 0 < r) : (free d r).Coprime d := by
  apply Nat.coprime_of_dvd'
  intro p hp v h
  have e := (hp.pow_dvd_iff_le_factorization (k:=1) (free_pos d hr).ne').mp (by simpa)
  unfold free at e
  rw [Nat.factorization_div (part_dvd _ _),Finsupp.tsub_apply,at_part hp hd hr h] at e
  omega

#print axioms part_zero
#print axioms free_coprime

end
end Patch

end ThreeCubesResearch.QC
