import Dec30LCLevel

/-! Every label survives as a member of the exact bounded catalog at the smaller modulus. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

def catalog (n : ℤ) (T : ℕ → Vec) (q : ℕ) : Finset Vec :=
  (Icc (fun _ => -(q:ℤ)^4) (fun _ => (q:ℤ)^4)).filter fun X =>
    Hit n T q X ∧ Tiny 0 q X

theorem mem_catalog : X ∈ catalog n T q ↔ Hit n T q X ∧ Tiny 0 q X := by
  refine ⟨fun e => (mem_filter.mp e).2,fun x => mem_filter.mpr ⟨?_,x⟩⟩
  have h := x.2
  unfold Tiny at h
  rw [mul_zero,pow_zero,one_mul] at h
  have s : sz X ≤ (q:ℤ)^4 := by
    rcases (sz_nonneg X).eq_or_lt with t|t
    · rw [←t];positivity
    exact (le_self_pow₀ (by omega : 1 ≤ sz X) (by decide : (3:ℕ) ≠ 0)).trans h
  have v (i) := abs_le.mp ((coord X i).trans s)
  exact mem_Icc.mpr ⟨fun i => (v i).1,fun i => (v i).2⟩

theorem include_drop (row : Row n T) (bp : 0 < b) (g : Band S s)
    (si : I ⊆ S) (e : Hit n T (modAt b I) X)
    (x : Tiny h (modAt b I) X) (z : (s+1)*k ≤ h)
    (u : rise k J I) : X ∈ catalog n T (modAt b J) := by
  apply mem_catalog.mpr
  refine ⟨Hit.down row e (modAt.pos bp (g.pr.subset si)) (modAt.dvd b u.1),
    Tiny.down x ?_⟩
  have l := g.prod_upper (sdiff_subset.trans si : I \ J ⊆ S)
  rw [u.2] at l
  have v := l.trans (Nat.pow_le_pow_right (by decide : 0 < 2) z)
  unfold modAt
  rw [←prod_sdiff (f:=fun x => x) u.1]
  rw [mul_left_comm (2^h)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ v)

#print axioms mem_catalog
#print axioms include_drop

end
end ThreeCubesResearch.LC
