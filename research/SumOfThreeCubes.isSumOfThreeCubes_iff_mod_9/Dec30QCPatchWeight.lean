import Dec30QCPatchLayer

/-! The total valuation at a prime is bounded by its contribution to a small factorial plus one tail unit. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Finset
variable {Z X s i j k n d N r g q p a b M H : ℕ} {x y : ℝ} {c t u : ℤ}

theorem load (z : 4 ≤ Z) (no : ¬Quick x Z) (hp : p.Prime) (b : X ≤ Z)
    (xp : 0 < X) :
    (∑ r ∈ indices x Z, r.factorization p)*X ≤
      100*(indices x Z).card*(X.factorial.factorization p+1) := by
  let S := indices x Z
  let f := fun i => (multiples S (p^i)).card
  let A := Nat.log p X+1
  let B := Nat.log p (Z^10)+1
  let C := Nat.log p (Z^95)+1
  have z0 : 0 < Z := by omega
  have l : X ≤ Z^10 := b.trans (Nat.le_self_pow (by decide) _)
  have e : Z^10 ≤ Z^95 := Nat.pow_le_pow_right z0 (by decide)
  have aa : 1 ≤ A := Nat.succ_le_succ (Nat.zero_le _)
  have ab : A ≤ B := Nat.succ_le_succ (Nat.log_mono_right l)
  have bc : B ≤ C := Nat.succ_le_succ (Nat.log_mono_right e)
  have ls (r : ℕ) (h : r ∈ S) : 0 < r ∧ r ≤ Z^95 :=
    ⟨(pow_pos z0 _).trans_le (mem h).1,(mem h).2.1⟩
  have near : (∑ i ∈ Ico 1 A, f i)*X ≤ 80*S.card*X.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p X < A from Nat.lt_succ_self _),
      sum_mul,mul_sum]
    apply sum_le_sum
    intro i hi
    have low : p^i ≤ X :=
      (Nat.pow_le_pow_right hp.pos (Nat.le_of_lt_succ (mem_Ico.mp hi).2)).trans
        (Nat.pow_log_le_self _ xp.ne')
    exact floor_gain (pow_pos hp.pos _) low (frequency z no (pow_pos hp.pos i) (low.trans l))
  have mid : (∑ i ∈ Ico A B, f i)*X ≤ 2*(40*S.card) := by
    apply (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self hp.one_lt X).le).trans
    apply tail f hp ab
    intro i hi
    have low : p^i ≤ Z^10 :=
      (Nat.pow_le_pow_right hp.pos (Nat.le_of_lt_succ (mem_Ico.mp hi).2)).trans
        (Nat.pow_log_le_self _ (pow_pos z0 _).ne')
    exact frequency z no (pow_pos hp.pos _) low
  have far : (∑ i ∈ Ico B C, f i)*X ≤ 8*S.card := by
    have t := tail f hp bc (n:=Z^95) (fun i _ => plain z0 (p^i))
    have a := (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self hp.one_lt (Z^10)).le).trans t
    rw [show 2*Z^95=2*Z^85*Z^10 by ring] at a
    have u := le_of_mul_le_mul_right a (pow_pos z0 10)
    calc
      _ ≤ 2*Z^85*Z := Nat.mul_le_mul u b
      _ = 2*Z^86 := by ring
      _ ≤ 2*Z^89 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right z0 (by decide))
      _ ≤ _ := (Nat.mul_le_mul_left 2 (lower z no)).trans_eq (by unfold S;ring)
  rw [layers S hp ls]
  change (∑ i ∈ Ico 1 C, f i)*X ≤ 100*S.card*_
  rw [← sum_Ico_consecutive _ (aa.trans ab) bc,← sum_Ico_consecutive _ aa ab,
    add_mul,add_mul]
  linarith only [near,mid,far,Nat.zero_le S.card,Nat.zero_le (S.card*X.factorial.factorization p)]

#print axioms load

end
end Patch

end ThreeCubesResearch.QC
