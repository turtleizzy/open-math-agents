import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Every coset of cubes is reached by 1 + d times a cube or a pure term,
when d is a noncube. A polynomial of degree at most p - 1 supplies two
successive elements in the two different nontrivial cosets. -/
namespace ThreeCubesResearch.ReciprocalPlane
open Polynomial

variable {p m : ℕ} [Fact p.Prime]

theorem unit_cube {r : ZMod p} (hm : 3*m=p-1) (hr : r^m=1) :
    ∃ z, z^3=r := by
  have hp := (Fact.out : p.Prime).two_le
  have mp : 0<m := by omega
  have ne : r≠0 := by
    intro h
    rw [h,zero_pow mp.ne'] at hr
    exact zero_ne_one hr
  let t : (ZMod p)ˣ := Units.mk0 r ne
  have ht : t^m=1 := by
    apply Units.ext
    simpa [t] using hr
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α:=(ZMod p)ˣ)
  obtain ⟨j,he⟩ := (Submonoid.mem_powers_iff t g).mp (hg t)
  have ho := orderOf_eq_card_of_forall_mem_powers hg
  rw [Nat.card_eq_fintype_card,ZMod.card_units,←hm] at ho
  rw [←he,←pow_mul] at ht
  have hd := orderOf_dvd_of_pow_eq_one ht
  rw [ho] at hd
  obtain ⟨u,hu⟩ := Nat.dvd_of_mul_dvd_mul_right mp hd
  rw [hu,mul_comm,pow_mul] at he
  refine ⟨↑(g^u),?_⟩
  simpa [t] using congrArg (fun z : (ZMod p)ˣ => (z:ZMod p)) he

theorem successive (hm : 3*m=p-1) :
    ∃ x : ZMod p, x^m≠1 ∧ (x+1)^m≠1 ∧ (x+1)^m≠x^m := by
  have hp := (Fact.out : p.Prime).two_le
  have mp : 0<m := by omega
  let U : (ZMod p)[X] := X^m
  let V : (ZMod p)[X] := (X+1)^m
  have hu : U-1≠0 := by
    intro h
    simpa [U,zero_pow mp.ne'] using congrArg (eval 0) h
  have hv : V-1≠0 := by
    intro h
    simpa [V,zero_pow mp.ne'] using congrArg (eval (-1)) h
  have he : V-U≠0 := by
    intro h
    simpa [U,V,zero_pow mp.ne'] using congrArg (eval 0) h
  let f := (U-1)*(V-1)*(V-U)
  have hn : f≠0 := mul_ne_zero (mul_ne_zero hu hv) he
  have ud : U.natDegree=m := natDegree_X_pow m
  have vd : V.natDegree=m := by
    have g : (X+1 : (ZMod p)[X]).natDegree=1 := by
      simpa using (natDegree_X_add_C (1:ZMod p))
    simp [V,natDegree_pow,g]
  have dx : (U-1).natDegree ≤ m := (natDegree_sub_le _ _).trans (by simp [ud])
  have dy : (V-1).natDegree ≤ m := (natDegree_sub_le _ _).trans (by simp [vd])
  have dz : (V-U).natDegree ≤ m := (natDegree_sub_le _ _).trans (by simp [ud,vd])
  have df : f.natDegree ≤ m+m+m :=
    natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add dx dy)) dz)
  have ex : ∃ x, eval x f ≠ 0 := by
    by_contra no
    have h : ∀ x, eval x f=0 := fun x => Classical.byContradiction fun hx => no ⟨x,hx⟩
    have le : Finset.univ ⊆ f.roots.toFinset := by
      intro x _
      rw [Multiset.mem_toFinset,mem_roots hn]
      exact h x
    have := (Finset.card_le_card le).trans
      (f.roots.toFinset_card_le.trans ((Polynomial.card_roots' f).trans df))
    rw [Finset.card_univ,ZMod.card] at this
    omega
  obtain ⟨x,hx⟩ := ex
  refine ⟨x,?_,?_,?_⟩ <;> intro h <;> apply hx <;> simp [f,U,V,h]

#print axioms unit_cube
#print axioms successive
end ThreeCubesResearch.ReciprocalPlane
