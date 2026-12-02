import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace ThreeCubesResearch.Singer
open Finset

/-- A two-dimensional vector subspace of a cubic field has q²−1 nonzero
elements, and at least q−1 multiply into the subspace under any unit.
The counting argument below forces all three multiplicative classes. -/
theorem three_colors {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (χ : G → ZMod 3) (mulχ : ∀ a b, χ (a*b)=χ a+χ b)
    (L : Finset G) (q : ℕ) (hq : 2≤q) (hc : L.card=q^2-1)
    (c1 : 3*(univ.filter (fun t : G => χ t=1)).card=q^3-1)
    (overlap : ∀ t : G, q-1≤(L.filter (fun x => t*x ∈ L)).card)
    (r : ZMod 3) : ∃ x∈L, χ x=r := by
  classical
  by_contra! miss
  let C := univ.filter (fun t : G => χ t=1)
  let A := L.filter (fun x => χ x=r+1)
  let B := L.filter (fun x => χ x=r+2)
  have either (v : ZMod 3) (h : v≠r) : v=r+1 ∨ v=r+2 := by
    have e : ∀ a b : ZMod 3, a≠b → a=b+1 ∨ a=b+2 := by decide
    exact e v r h
  have noth (a : ZMod 3) : a+1≠a+2 := by revert a; decide
  have cp : A.card+B.card=L.card := by
    have un : A ∪ B=L := by
      ext x
      simp only [A,B,mem_union,mem_filter]
      exact ⟨fun h => h.elim (·.1) (·.1), fun h => (either _ (miss _ h)).elim
        (fun e => Or.inl ⟨h,e⟩) (fun e => Or.inr ⟨h,e⟩)⟩
    have dis : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro x ha hb
      exact noth _ ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
    rw [←Finset.card_union_of_disjoint dis,un]
  let fibers (t : G) := L.filter (fun x => t*x∈L)
  have ub : (C.sigma fibers).card≤(A×ˢB).card := by
    apply Finset.card_le_card_of_injOn (fun i : Sigma (fun _ : G => G) => (i.2,i.1*i.2))
    · rintro ⟨t,x⟩ hi
      obtain ⟨ht,hx⟩ := Finset.mem_sigma.mp hi
      obtain ⟨hl,htl⟩ := Finset.mem_filter.mp hx
      have tp := (mem_filter.mp ht).2
      have x1 : χ x=r+1 := by
        rcases either _ (miss x hl) with h|h
        · exact h
        · exfalso
          apply miss (t*x) htl
          rw [mulχ,tp,h]
          generalize r=z
          revert z
          decide
      refine Finset.mem_product.mpr ⟨mem_filter.mpr ⟨hl,x1⟩,mem_filter.mpr ⟨htl,?_⟩⟩
      rw [mulχ,tp,x1]
      ring
    · rintro ⟨t,x⟩ _ ⟨u,y⟩ _ e
      have xy := congrArg Prod.fst e
      change x=y at xy
      subst y
      have tu := congrArg Prod.snd e
      change t*x=u*x at tu
      exact congrArg (fun z : G => Sigma.mk z x) (mul_right_cancel tu)
  have low : C.card*(q-1)≤(C.sigma fibers).card := by
    rw [Finset.card_sigma]
    simpa using Finset.sum_le_sum (s:=C) (f:=fun _ => q-1) (g:=fun t => (fibers t).card) (fun t _ => overlap t)
  rw [Finset.card_product] at ub
  change 3*C.card=q^3-1 at c1
  have ab := low.trans ub
  have hq' : 0<q^2 := by positivity
  have hq'' : 0<q^3 := by positivity
  have e1 : A.card+B.card+1=q^2 := by omega
  have e1z : (A.card:ℤ)+B.card+1=(q:ℤ)^2 := by exact_mod_cast e1
  have s1 : (A.card:ℤ)+B.card=q^2-1 := by omega
  have e2 : 3*C.card+1=q^3 := by omega
  have e2z : 3*(C.card:ℤ)+1=(q:ℤ)^3 := by exact_mod_cast e2
  have s2 : 3*(C.card:ℤ)=q^3-1 := by omega
  have s3 : (C.card:ℤ)*((q:ℤ)-1)≤(A.card:ℤ)*B.card := by
    have hh : (C.card:ℤ)*((q-1:ℕ):ℤ)≤(A.card:ℤ)*B.card := by exact_mod_cast ab
    simpa only [Nat.cast_sub (by omega : 1≤q),Nat.cast_one] using hh
  have pos : 0<((q:ℤ)-1)^4 := pow_pos (by omega) _
  have ss : ((q:ℤ)^2-1)^2=((A.card:ℤ)+B.card)^2 := by rw [s1]
  have qq := congrArg (fun z:ℤ => z*((q:ℤ)-1)) s2
  nlinarith only [ss,qq,s3,pos,sq_nonneg ((A.card:ℤ)-B.card)]

#print axioms three_colors

end ThreeCubesResearch.Singer
