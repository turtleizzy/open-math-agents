import Dec30LBLift

/-! Allocating one third of the length allowance to each summand. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

def tight (D q : ℕ) (W : Vec) := (D:ℤ)*sz W^3 < (q:ℤ)^2

def factor (D s r : ℕ) := 27*D*s^2*r

theorem budget_add (u : tight (27*D) q U) (v : tight (27*D) q V)
    (w : tight (27*D) q W) : tight D q (U+V+W) := by
  unfold tight at *
  push_cast at *
  let g := max (sz U) (max (sz V) (sz W))
  have t : 27*(D:ℤ)*g^3 < (q:ℤ)^2 := by
    unfold g
    rcases le_total (sz U) (max (sz V) (sz W)) with l|l
    · rw [max_eq_right l]
      rcases le_total (sz V) (sz W) with e|e
      · rwa [max_eq_right e]
      rwa [max_eq_left e]
    rwa [max_eq_left l]
  have h : sz (U+V+W) ≤ 3*g := by
    have l : sz U ≤ g := le_max_left ..
    have k : max (sz V) (sz W) ≤ g := le_max_right ..
    linarith [add_sz (U+V) W,add_sz U V,(le_max_left ..).trans k,(le_max_right ..).trans k]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sz_nonneg _) h 3)
    (Int.natCast_nonneg D))
  linarith

theorem budget_w (small : (factor D s r:ℤ)*sz W^3 < (r:ℤ)*q^2)
    (p : 0 < b) (l : b ≤ s^2*d^2) (h : |z| ≤ (b:ℤ)) :
    tight (27*D) (q*b*d) (z • W) := by
  have w : 0 ≤ sz W := sz_nonneg W
  unfold factor at small
  push_cast at small
  have j : 27*(D:ℤ)*s^2*sz W^3 < (q:ℤ)^2 := by
    apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg r)
    linarith
  have dp : 0 < d := by
    by_contra! t
    simp [Nat.eq_zero_of_le_zero t] at l
    omega
  have k := mul_lt_mul_of_pos_left j (by positivity : (0:ℤ) < (b:ℤ)^2*d^2)
  have a : (b:ℤ) ≤ (s:ℤ)^2*d^2 := by exact_mod_cast l
  unfold tight
  rw [sc_sz]
  push_cast
  have g : |z|^3 ≤ (b:ℤ)^2*((s:ℤ)^2*d^2) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h 2) (h.trans a) (abs_nonneg _) (sq_nonneg _)
  rw [mul_pow |z|]
  linarith only [k,mul_le_mul_of_nonneg_right g (show 0 ≤ 27*(D:ℤ)*sz W^3 by positivity)]

#print axioms budget_w

theorem fee (d2 : d^2 ≤ b) (h : (H:ℤ)*x^2 < b) (hp : 1 ≤ (H:ℤ)) :
    (H:ℤ)*((d:ℤ)*|x|)^3 < (b:ℤ)^3 := by
  have k : (0:ℤ) < b := lt_of_le_of_lt (mul_nonneg (by omega) (sq_nonneg _)) h
  have l : (H:ℤ)*((d:ℤ)*|x|)^2 < (b:ℤ)^2 := by
    rw [mul_pow,sq_abs,mul_left_comm]
    have z : (d:ℤ)^2 ≤ b := by exact_mod_cast d2
    exact (mul_le_mul_of_nonneg_right z (by positivity)).trans_lt
      ((mul_lt_mul_of_pos_left h k).trans_eq (pow_two _).symm)
  have z : (d:ℤ)*|x| ≤ b := le_of_sq_le_sq
    ((le_mul_of_one_le_left (sq_nonneg _) hp).trans l.le) k.le
  rw [pow_succ,←mul_assoc,pow_succ (b:ℤ)]
  exact (mul_le_mul_of_nonneg_left z (by positivity)).trans_lt (mul_lt_mul_of_pos_right l k)

theorem budget_pair (bound : sz U^3 ≤ (C:ℤ)*q^2)
    (l : b ≤ s^2*d^2) (d2 : d^2 ≤ b)
    (u : (factor D s C:ℤ)*x^2 < b) (pos : 0 < factor D s C) (j : 0 < q) :
    tight (27*D) (q*b*d) (((d:ℤ)*x) • U) := by
  have h := fee d2 u (by omega)
  have sb : (b:ℤ) ≤ (s:ℤ)^2*d^2 := by exact_mod_cast l
  have bp : 0 < b := by
    exact (Nat.cast_pos (α:=ℤ)).mp (lt_of_le_of_lt (by positivity) u)
  have sp : 0 < s := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at l;omega
  unfold factor at h
  push_cast at h
  unfold tight
  rw [sc_sz,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),mul_pow ((d:ℤ)*|x|)]
  push_cast
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (s:ℤ))
  linarith only [mul_le_mul_of_nonneg_left bound
    (show 0 ≤ (s:ℤ)^2*27*D*((d:ℤ)*|x|)^3 by positivity),
    mul_lt_mul_of_pos_right h (show 0 < (q:ℤ)^2 by positivity),
    mul_le_mul_of_nonneg_left sb (show 0 ≤ (b:ℤ)^2*q^2 by positivity)]

#print axioms budget_pair

end
end ThreeCubesResearch.LB
