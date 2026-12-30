import Dec30LBContent

/-! Crossing a fixed normalized length by raising one prime power. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

theorem first_cross (pr : r.Prime) (pa : 0 < A) (nz : W ≠ 0)
    (sm : tight A q W) :
    ∃ k : ℕ, (q:ℤ)^2 ≤ (A:ℤ)*sz W^3*r^k ∧ (A:ℤ)*sz W^3*r^k < (r:ℤ)*q^2 := by
  have p := sz_pos nz
  have o : ∃ k : ℕ, (q:ℤ)^2 ≤ (A:ℤ)*sz W^3*r^k := by
    have t : q^2 ≤ r^(q^2) := (Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_left pr.two_le _)
    have h : 0 < (A:ℤ)*sz W^3 := by positivity
    exact ⟨q^2,le_trans (by exact_mod_cast t : (q:ℤ)^2 ≤ (r:ℤ)^(q^2))
      (le_mul_of_one_le_left (by positivity) (by omega))⟩
  refine ⟨Nat.find o,Nat.find_spec o,?_⟩
  have rp := pr.pos
  cases e : Nat.find o with
  | zero =>
    have u := Nat.find_spec o
    rw [e,pow_zero,mul_one] at u
    exact (sm.not_ge u).elim
  | succ k =>
    have w := Nat.find_min o (m:=k) (by omega)
    have t := lt_of_not_ge w
    rw [pow_succ (r:ℤ) k,←mul_assoc,mul_comm (r:ℤ)]
    exact mul_lt_mul_of_pos_right t (by positivity)

theorem crossing (pr : r.Prime) (pa : 0 < A) (nz : W ≠ 0)
    (sm : tight A q W) :
    ∃ k : ℕ, ((↑(q*r^k:ℕ)):ℤ)^2 ≤ (A:ℤ)*sz (((r^k:ℕ):ℤ) • W)^3 ∧
      (A:ℤ)*sz (((r^k:ℕ):ℤ) • W)^3 < (r:ℤ)*((↑(q*r^k:ℕ)):ℤ)^2 := by
  obtain ⟨k,l,t⟩ := first_cross pr pa nz sm
  have hp := pr.pos
  refine ⟨k,?_⟩
  rw [sc_sz,abs_of_nonneg (Int.natCast_nonneg _)]
  push_cast
  constructor
  · linarith only [mul_le_mul_of_nonneg_right l (sq_nonneg ((r:ℤ)^k))]
  · linarith only [mul_lt_mul_of_pos_right t (show 0 < ((r:ℤ)^k)^2 by positivity)]

#print axioms crossing

end
end ThreeCubesResearch.LB
