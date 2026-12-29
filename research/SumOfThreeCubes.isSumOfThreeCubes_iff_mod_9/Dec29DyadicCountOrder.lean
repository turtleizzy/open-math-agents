import Mathlib

/-! Converting a difference of dyadic powers into a difference of indices at a fixed odd prime. -/
namespace ThreeCubesResearch.DyadicCount

variable {p i j k c : ℕ}

theorem transfer (hp : p.Prime) (o : Odd p) (z : 0< j)
    (w : p^k∣c*(2^j-1)) : p^k∣c*(2^(p-1)-1)*j := by
  by_cases a : c=0
  · simp [a]
  let _ : Fact p.Prime := ⟨hp⟩
  have t := Nat.coprime_two_left.mpr o
  have r : 1<2^(p-1) := one_lt_pow₀ (by decide) (by have := hp.two_le;omega)
  have d : p∣2^(p-1)-1 := (Nat.modEq_iff_dvd' r.le).mp
    (Nat.ModEq.pow_card_sub_one_eq_one hp t).symm
  have u : ¬ p∣2^(p-1) := hp.coprime_iff_not_dvd.mp (t.symm.pow_right _)
  have b : 2^j-1∣(2^(p-1))^j-1^j := by
    rw [pow_right_comm,one_pow]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (2^j) 1 (p-1)
  have m := w.trans (Nat.mul_dvd_mul_left c b)
  have e := Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left r z.ne')
  have f := Nat.sub_ne_zero_of_lt r
  rw [padicValNat_dvd_iff_le (mul_ne_zero a e),padicValNat.mul a e,
    padicValNat.pow_sub_pow o r d u z.ne'] at m
  rw [padicValNat_dvd_iff_le (mul_ne_zero (mul_ne_zero a f) z.ne'),
    padicValNat.mul (mul_ne_zero a f) z.ne',padicValNat.mul a f,add_assoc]
  exact m

theorem change_index (hp : p.Prime) (o : Odd p) (l : i< j)
    (w : p^k∣c*(2^j-2^i)) : p^k∣c*(2^(p-1)-1)*(j-i) := by
  apply transfer hp o (Nat.sub_pos_of_lt l)
  have u := (Nat.coprime_two_right.mpr o).pow_left k
  apply (u.pow_right i).dvd_of_dvd_mul_left
  rw [mul_left_comm, Nat.mul_sub,←pow_add,Nat.add_sub_of_le l.le,mul_one]
  exact w

#print axioms transfer
#print axioms change_index

end ThreeCubesResearch.DyadicCount
