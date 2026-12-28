import Dec28DoubleSieve

/-! Four consecutive choices suffice to make the resultant nonzero. -/
namespace ThreeCubesResearch.CubicBalance

open EisensteinResidual QuadraticAlgebra Finset
variable {K : ℤ}

theorem four_choices (hk : 0<K) (n l : ℤ) (B : Eis) :
    ∃ j : ℤ, l≤j ∧ j≤l+3 ∧ ResidualTransfer.bad n B (K*j) ≠ 0 := by
  let a := -(n*B.re^3)
  let b := n*B.im^3
  let c := n*(B.re-B.im)^3
  let S : Finset ℤ := {a,b,c}
  have le : S.card≤3 := by
    have e := card_insert_le a ({b,c} : Finset ℤ)
    have f := card_insert_le b ({c} : Finset ℤ)
    rw [card_singleton] at f
    unfold S
    omega
  by_contra! wrong
  have d : (Icc l (l+3)).card≤S.card := by
    apply card_le_card_of_injOn (fun j : ℤ => (K*j)^3)
    · intro j hj
      obtain ⟨hl,hu⟩ := mem_Icc.mp hj
      have w := wrong j hl hu
      simp only [ResidualTransfer.bad,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at w
      simp only [S,mem_coe,mem_insert,mem_singleton,a,b,c]
      exact or_assoc.mp w
    intro i _ j _ eq
    exact mul_left_cancel₀ hk.ne' ((show Odd 3 by decide).pow_injective eq)
  rw [Int.card_Icc] at d
  omega

#print axioms four_choices

end ThreeCubesResearch.CubicBalance
