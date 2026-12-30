import Dec30QCPatchPart

/-! A factorial bound controls the product of the removed factors, uniformly in their prime support. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Finset
variable {Z X s i j k n d N r g q p a b M H : ℕ} {x y : ℝ} {c t u : ℤ}

theorem budget (z : 4 ≤ Z) (no : ¬Quick x Z) (hd : 0 < d) (b : X ≤ Z)
    (xp : 0 < X) :
    (∏ r ∈ indices x Z, part d r)^X ∣ (X.factorial*d)^(100*(indices x Z).card) := by
  let S := indices x Z
  have z0 : 0 < Z := by omega
  have pr (r : ℕ) (h : r ∈ S) : 0 < r := (pow_pos z0 _).trans_le (mem h).1
  have pp (r : ℕ) (h : r ∈ S) : part d r ≠ 0 := (part_pos d (pr r h)).ne'
  have f := Nat.factorial_pos X
  refine (Nat.factorization_prime_le_iff_dvd
    (pow_ne_zero _ (prod_ne_zero_iff.mpr pp)) (by positivity)).mp ?_
  intro p hp
  rw [Nat.factorization_pow,Nat.factorization_pow,Nat.factorization_mul f.ne' hd.ne',
    Finsupp.smul_apply,Finsupp.smul_apply,Finsupp.add_apply,
    Nat.factorization_prod_apply pp,smul_eq_mul,smul_eq_mul]
  by_cases div : p ∣ d
  · have h : 1 ≤ d.factorization p :=
      (hp.pow_dvd_iff_le_factorization hd.ne').mp (by simpa)
    rw [sum_congr (s₂:=S) rfl (fun i hi => at_part hp hd (pr i hi) div),mul_comm X]
    exact (load z no hp b xp).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _))
  · rw [sum_eq_zero (fun r h => part_zero hd (pr r h) div),mul_zero]
    exact Nat.zero_le _

theorem mass (z : 4 ≤ Z) (no : ¬Quick x Z) (hd : 0 < d) (b : X ≤ Z)
    (xp : 2 ≤ X) (small : d ≤ 2^X) :
    ∏ r ∈ indices x Z, part d r ≤ (X^200)^(indices x Z).card := by
  have x0 : 0 < X := by omega
  have ub := Nat.le_of_dvd (show 0 < (X.factorial*d)^(100*(indices x Z).card)
    from pow_pos (Nat.mul_pos (Nat.factorial_pos _) hd) _) (budget z no hd b x0)
  apply le_of_pow_le_pow_left₀ x0.ne' (Nat.zero_le _)
  refine ub.trans ?_
  calc
    _ ≤ (X^X*X^X)^(100*(indices x Z).card) :=
      Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.factorial_le_pow _)
        (small.trans (Nat.pow_le_pow_left xp _))) _
    _ = _ := by rw [← pow_add,← pow_mul,← pow_mul,← pow_mul];congr 1;ring

theorem select (z : 4 ≤ Z) (no : ¬Quick x Z) (hd : 0 < d) (b : X^200 ≤ Z)
    (xp : 2 ≤ X) (small : d ≤ 2^X) :
    ∃ r ∈ indices x Z, part d r ≤ Z := by
  by_contra! fail
  have non : (indices x Z).Nonempty := by
    have l := lower z no
    have y : 0 < Z^89 := by positivity
    exact card_pos.mp (by omega)
  have e := mass z no hd ((Nat.le_self_pow (by decide) _).trans b) xp small
  apply (not_lt_of_ge e)
  rw [← prod_const]
  exact prod_lt_prod_of_nonempty (fun _ _ => by positivity) (fun i h => b.trans_lt (fail i h)) non

#print axioms budget
#print axioms select

end
end Patch

end ThreeCubesResearch.QC
