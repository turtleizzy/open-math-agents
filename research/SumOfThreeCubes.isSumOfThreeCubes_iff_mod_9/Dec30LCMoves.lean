import Dec30LCCatalog

/-! An upward move keeps a fixed triple and raises its normalized height saving. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

def activeTests (n : ℤ) (T : ℕ → Vec) (b h : ℕ) (S : Finset ℕ) :=
  S.powerset.filter fun I => Good n T h (modAt b I)

theorem enlarge (row : Row n T) (bp : 0 < b) (g : Band S s)
    (si : I ⊆ S) (e : Hit n T (modAt b I) X)
    (x : Tiny h (modAt b I) X)
    (u : A ∈ powersetCard t (support n T b S X \ I)) :
    I ∪ A ∈ activeTests n T b (h+s*t) S := by
  obtain ⟨d,c⟩ := mem_powersetCard.mp u
  have f : A ⊆ support n T b S X := d.trans sdiff_subset
  have v : A ⊆ S := f.trans (filter_subset ..)
  have di : Disjoint A I := disjoint_left.mpr fun _ a => (mem_sdiff.mp (d a)).2
  have base := Hit.down row e (modAt.pos bp (g.pr.subset si))
    (show b ∣ modAt b I from dvd_mul_right ..)
  refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset si v),X,
    from_mask row bp g.pr base (union_subset (Hit.mask row bp g.pr si e) f),Tiny.up x ?_⟩
  have z := g.prod_lower v
  rw [c] at z
  unfold modAt
  rw [mul_left_comm (2^(s*t)),union_comm I,prod_union di]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ z)

def label (n : ℤ) (T : ℕ → Vec) (h q : ℕ) : Vec :=
  if e : Good n T h q then Classical.choose e else 0

theorem label_spec (e : Good n T h q) :
    Hit n T q (label n T h q) ∧ Tiny h q (label n T h q) := by
  rw [label,dif_pos e]
  exact Classical.choose_spec e

#print axioms enlarge
#print axioms label_spec

end
end ThreeCubesResearch.LC
