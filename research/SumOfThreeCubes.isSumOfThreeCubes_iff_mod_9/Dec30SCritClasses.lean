import Dec30SCritCount

/-! Partition by the three kinds of moves to get a single numerical
bound for one orientation in an arbitrary Boolean cube. -/
namespace ThreeCubesResearch.SCrit
open Finset

namespace Count

/-- Sizes used in a switching argument. The five choices are the short
side cutoff l, the strong supply cutoff R, and the three numbers of flips. -/
structure Sizes where
  l : ℕ
  R : ℕ
  t : ℕ
  j : ℕ
  k : ℕ
  t_le : t ≤ l
  j_le : j ≤ R
  k_le : k ≤ l

def cost (b : Sizes) (d y : ℕ) : ℕ :=
  3^d / 2^(d-2*b.l) +
  y * d.choose b.t / b.l.choose b.t +
  y * d.choose b.j / b.R.choose b.j +
  2^d * (b.R+b.k).choose b.k / b.l.choose b.k

structure Protocol (b : Sizes) (S : Bits) (X Y : Region) (F : Bits → Bits) : Prop where
  source : ∀ x ∈ X, x ⊆ S
  label : ∀ x ∈ X, F x ⊆ S
  weak : ∀ x ∈ X, ∀ t ⊆ x \ F x, #t = b.t → x \ t ∈ Y
  strong : ∀ x ∈ X, ∀ t ⊆ F x \ x, #t = b.j → x ∪ t ∈ Y
  retain : ∀ x ∈ X, ∀ t ⊆ x ∩ F x, #t = b.k → F (x \ t) = F x

variable {S : Bits} {X Y : Region} {F : Bits → Bits} {b : Sizes}

theorem Protocol.estimate (p : Protocol b S X Y F) : #X ≤ cost b #S #Y := by
  let A := X.filter fun x => #x < 2*b.l
  let B := X.filter fun x => b.l ≤ #(x \ F x)
  let C := X.filter fun x => b.R ≤ #(F x \ x)
  let D := X.filter fun x => b.l ≤ #(x ∩ F x) ∧ #(F x \ x) ≤ b.R
  have cover : X ⊆ A ∪ B ∪ C ∪ D := by
    intro x hx
    simp only [A,B,C,D,mem_union,mem_filter,hx,true_and]
    have t := card_sdiff_add_card_inter x (F x)
    omega
  have bound : #X ≤ #A + #B + #C + #D := by
    exact (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have ba : #A * 2^(#S-2*b.l) ≤ 3^#S := light
    (fun x h => p.source x (mem_filter.mp h).1) (fun x h => (mem_filter.mp h).2)
  have bb : #B * b.l.choose b.t ≤ #Y * (#S).choose b.t := by
    apply remove (F:=fun x => x \ F x)
    · exact fun x h => (mem_filter.mp h).2
    · exact fun x _ _ hi => (mem_sdiff.mp hi).1
    · exact fun x h => p.source x (mem_filter.mp h).1
    · exact fun x h => p.weak x (mem_filter.mp h).1
  have bc : #C * b.R.choose b.j ≤ #Y * (#S).choose b.j := by
    apply insert_bits (F:=fun x => F x \ x)
    · exact fun x h => (mem_filter.mp h).2
    · intro x hx i hi
      exact mem_sdiff.mpr ⟨p.label x (mem_filter.mp hx).1 (mem_sdiff.mp hi).1,
        (mem_sdiff.mp hi).2⟩
    · exact fun x h => p.strong x (mem_filter.mp h).1
  have bd : #D * b.l.choose b.k ≤ 2^#S * (b.R+b.k).choose b.k := by
    apply reverse (F:=F)
    · exact fun x h => (mem_filter.mp h).2.1
    · exact fun x h => (mem_filter.mp h).2.2
    · exact fun x h => p.source x (mem_filter.mp h).1
    · exact fun x h => p.retain x (mem_filter.mp h).1
  unfold cost
  apply bound.trans
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    ((Nat.le_div_iff_mul_le (by positivity)).mpr ba)
    ((Nat.le_div_iff_mul_le (Nat.choose_pos b.t_le)).mpr bb))
    ((Nat.le_div_iff_mul_le (Nat.choose_pos b.j_le)).mpr bc))
    ((Nat.le_div_iff_mul_le (Nat.choose_pos b.k_le)).mpr bd)

#print axioms Protocol.estimate

end Count
end ThreeCubesResearch.SCrit
