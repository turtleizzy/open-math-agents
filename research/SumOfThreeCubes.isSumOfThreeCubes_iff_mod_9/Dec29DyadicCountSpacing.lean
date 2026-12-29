import Dec29DyadicCountOrder
import Dec29BlockCancel

/-! Spacing for a repeated normalized displacement. -/
namespace ThreeCubesResearch.DyadicCount

open Stride Block

variable {p i j h r : ℕ} {z x c : ℤ}

theorem index_int (hp : p.Prime) (o : Odd p) (l : i< j)
    (w : (↑(p^h:ℕ):ℤ)∣((2:ℤ)^j-2^i)*z) :
    (p:ℤ)^h ∣ z*↑(2^(p-1)-1:ℕ)*↑(j-i:ℕ) := by
  have u : 2^i ≤ 2^j := Nat.pow_le_pow_right (by decide) l.le
  rw [mul_comm,show (2:ℤ)^j-2^i=↑(2^j-2^i:ℕ) by rw [Nat.cast_sub u];push_cast;rfl,
    Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at w
  rw [← Nat.cast_pow, Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_mul,
    Int.natAbs_natCast,Int.natAbs_natCast]
  exact change_index hp o l w

def factor (p r : ℕ) (c : ℤ) := 3*c.natAbs*(2^(p-1)-1)*p^(r*5)

theorem spacing (hp : p.Prime) (o : Odd p) (l : i< j)
    (u : ¬ (p:ℤ)^r ∣ x) (nc : c≠0)
    (w : (↑(p^h:ℕ):ℤ) ∣ ((2:ℤ)^j-2^i)*3*c*x^5) :
    p^h ≤ factor p r c*(j-i) := by
  let k : ℤ := 3*c*↑(2^(p-1)-1:ℕ)*↑(j-i:ℕ)
  rw [show ((2:ℤ)^j-2^i)*3*c*x^5=((2:ℤ)^j-2^i)*(3*c*x^5) by ring] at w
  have e : (p:ℤ)^h∣k*x^5 := by
    convert index_int hp o l w using 1
    unfold k
    ring
  have f : 0<2^(p-1)-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide)
    (by have := hp.two_le;omega))
  have g := Nat.sub_pos_of_lt l
  have hn : k≠0 := by unfold k;positivity
  by_contra! a
  have t : |k| *(p:ℤ)^(r*5)<(p:ℤ)^h := by
    unfold k
    simp only [abs_mul,show |(3:ℤ)|=3 by decide,Nat.abs_cast,Int.abs_eq_natAbs c]
    rw [mul_right_comm _ (↑(j-i:ℕ):ℤ)]
    exact_mod_cast a
  have m := Block.cancel hp e hn t
  rw [pow_mul,IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (5:ℕ)≠0)] at m
  exact u m

#print axioms index_int
#print axioms spacing

end ThreeCubesResearch.DyadicCount
