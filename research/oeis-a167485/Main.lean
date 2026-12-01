import A167485.DyadicCover
import A167485.DyadicScale
import FiniteCover

open A167485 in
theorem OMA.solution : type_of% @OMA.S_oeis_a167485.main := by
  intro n
  constructor
  · rintro ⟨m, hm, h⟩
    exact exclusions hm h
  · rintro ⟨h2, h5⟩
    by_cases hsmall : n ≤ 2^256+1
    · exact finite_initial_cover hsmall h2 h5
    · let R (x : ℕ) : Prop := ∃ b T : ℕ, ∃ P : Finset ℕ,
        T < b^2 ∧ (∀ p ∈ P, p.Prime ∧ b ≤ p ∧ p ≤ T) ∧ x ∈ P.subsetSum
      have hlarge : R (n-1) :=
        dyadic_cover (fun h hh s hlo hhi => dyadic_scale h s hh hlo hhi) (by omega)
      exact supported_initial (by omega : 0 < n) hlarge
