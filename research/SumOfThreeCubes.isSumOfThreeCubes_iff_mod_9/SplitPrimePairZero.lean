import SplitPrimeCubicCosets
import SplitPrimeFourier
import Mathlib.Tactic

namespace ThreeCubesResearch.SplitPrimePairZero

open scoped BigOperators

private theorem root_sum {p : ℕ} [Fact p.Prime] (hs : p%3=1) :
    (∑ x : ZMod p, if x^3=1 then 1 else 0 : ℕ)=3 := by
  let E : {x : ZMod p // x^3=1} ≃ {u : (ZMod p)ˣ // u^3=1} :=
    { toFun := fun x => ⟨Units.mk0 x.val (by
        intro h;have bad:=x.property;rw [h] at bad;norm_num at bad),Units.ext x.property⟩
      invFun := fun u => ⟨u.val,congrArg (fun v : (ZMod p)ˣ => (v:ZMod p)) u.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => by apply Subtype.ext;apply Units.ext;rfl }
  rw [←Finset.card_filter,←Fintype.card_subtype,←Nat.card_eq_fintype_card,Nat.card_congr E]
  exact SplitPrimeCubicCosets.three_roots hs

private theorem fiber {p : ℕ} [Fact p.Prime] (hs : p%3=1) (x : ZMod p) (hx : x≠0) :
    (∑ y : ZMod p, if x^3+y^3=0 then 1 else 0 : ℕ)=3 := by
  let E := (Units.mk0 (-x) (neg_ne_zero.mpr hx)).mulLeft
  have eq (t : ZMod p) : x^3+(-x*t)^3=0 ↔ t^3=1 := by
    constructor
    · intro h
      apply mul_left_cancel₀ (pow_ne_zero 3 hx)
      linear_combination -h
    · intro h;rw [mul_pow,h];ring
  have h := Fintype.sum_equiv E (fun t : ZMod p => if t^3=1 then 1 else 0 : ZMod p → ℕ)
    (fun y : ZMod p => if x^3+y^3=0 then 1 else 0 : ZMod p → ℕ) (fun t => by
      change (if t^3=1 then 1 else 0)=(if x^3+(-x*t)^3=0 then 1 else 0)
      simp only [eq t])
  exact h.symm.trans (root_sum hs)

theorem pair_sum {p : ℕ} [Fact p.Prime] (hs : p%3=1) :
    (∑ v : ZMod p × ZMod p, if v.1^3+v.2^3=0 then 1 else 0 : ℕ)=1+3*(p-1) := by
  rw [Fintype.sum_prod_type]
  let F (x : ZMod p) : ℕ := ∑ y : ZMod p, if x^3+y^3=0 then 1 else 0
  change ∑ x, F x=_
  have f0 : F 0=1 := by
    dsimp [F]
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · simp
    · intro b _ hb;simp [hb]
    · simp
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)),f0]
  have H : ∑ x ∈ (Finset.univ.erase (0 : ZMod p)), F x=
      ∑ _x ∈ (Finset.univ.erase (0 : ZMod p)), (3:ℕ) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact fiber hs x (Finset.ne_of_mem_erase hx)
  rw [H]
  simp [Finset.card_erase_of_mem,ZMod.card,Nat.mul_comm,Nat.add_comm]

theorem pair_zero {p : ℕ} [Fact p.Prime] (hs : p%3=1) :
    SplitPrimeFourier.pairZero p=1+3*(p-1) := pair_sum hs

#print axioms pair_sum
#print axioms pair_zero
end ThreeCubesResearch.SplitPrimePairZero
