import Mathlib.Tactic

/-! Coefficient and support bound of the multilinear lower sieve: only one block
may exceed its even degree, and its excess is exactly one. -/
namespace ThreeCubesResearch.SquarefreeSieveCoefficients
open Finset

noncomputable def upper (h r : ℕ) : ℝ := if h≤r then (-1:ℝ)^h else 0
noncomputable def tail (h r : ℕ) : ℝ := if h=r+1 then 1 else 0
noncomputable def correction {ι : Type*} [DecidableEq ι] (J : Finset ι) (h r : ι→ℕ) (j : ι) : ℝ :=
  ∏i∈J,if i=j then tail (h i) (r i) else upper (h i) (r i)
noncomputable def coefficient {ι : Type*} [DecidableEq ι] (J : Finset ι) (h r : ι→ℕ) : ℝ :=
  (∏i∈J,upper (h i) (r i)) - ∑j∈J,correction J h r j

private theorem upper_small (h r : ℕ) : |upper h r|≤1 := by
  dsimp only [upper];split <;> simp
private theorem tail_small (h r : ℕ) : |tail h r|≤1 := by
  dsimp only [tail];split <;> simp

private theorem prod_small {ι : Type*} (J : Finset ι) (f : ι→ℝ) (bound : ∀i∈J,|f i|≤1) :
    |∏i∈J,f i|≤1 := by
  rw [Finset.abs_prod]
  simpa using prod_le_prod (fun i _ => abs_nonneg (f i)) bound

private theorem singleton_error {ι : Type*} [DecidableEq ι] (J : Finset ι) (h r : ι→ℕ)
    {k : ι} (hk:k∈J) (bad : r k<h k) : coefficient J h r = -correction J h r k := by
  have zero : upper (h k) (r k)=0 := if_neg (not_le.mpr bad)
  rw [coefficient,prod_eq_zero hk zero,zero_sub,sum_eq_single k]
  · intro j _ ne
    apply prod_eq_zero hk
    rw [if_neg ne.symm,zero]
  · exact fun missing => (missing hk).elim

theorem abs_le_one {ι : Type*} [DecidableEq ι] (J : Finset ι) (h r : ι→ℕ) :
    |coefficient J h r|≤1 := by
  by_cases bad : ∃k∈J,r k<h k
  · obtain ⟨k,hk,hb⟩ := bad
    rw [singleton_error J h r hk hb,abs_neg]
    apply prod_small
    intro i hi;split
    · exact tail_small _ _
    · exact upper_small _ _
  · push Not at bad
    rw [coefficient,sum_eq_zero,sub_zero]
    · exact prod_small J _ (fun i _ => upper_small _ _)
    · intro j hj;apply prod_eq_zero hj
      rw [if_pos rfl,tail,if_neg (by have := bad j hj;omega)]

theorem support {ι : Type*} [DecidableEq ι] (J : Finset ι) (h r : ι→ℕ) (hn : coefficient J h r≠0) :
    (∀i∈J,h i≤r i) ∨ ∃k∈J,h k=r k+1 ∧ ∀i∈J,i≠k → h i≤r i := by
  by_cases good : ∀i∈J,h i≤r i
  · exact Or.inl good
  · push Not at good
    obtain ⟨k,hk,hb⟩ := good
    rw [singleton_error J h r hk hb,neg_ne_zero] at hn
    have factor (i) (hi:i∈J) : (if i=k then tail (h i) (r i) else upper (h i) (r i))≠0 :=
      fun z => hn (prod_eq_zero hi z)
    refine Or.inr ⟨k,hk,?_,?_⟩
    · have he := factor k hk
      simpa [tail] using he
    · intro i hi ne
      by_contra bigger
      exact factor i hi (by simp [ne,upper,bigger])

#print axioms abs_le_one
#print axioms support
end ThreeCubesResearch.SquarefreeSieveCoefficients
