import Dec28CycloFit

/-! The obstruction constant depends on the seed and not on the moving parameters. -/
namespace ThreeCubesResearch.CycloGap

variable {C r p : ℤ}

theorem constants (P D a b c N K L₀ M : ℤ) :
    ∃ C : ℤ, M≤C ∧ Limit P D a b c N K L₀ C := by
  let C := max M (max (max 4 (weight (P^2) (P*D) (D^2))) (max (heightV P D a b c)
    (max ((D^2*K)^2*L₀) |c^3*N^2|)))
  have h : |c^3*N^2|≤C := by unfold C;omega
  refine ⟨C,by unfold C;omega,⟨by unfold C;omega,by unfold C;omega,
    by unfold C;omega,by unfold C;omega,?_⟩⟩
  rw [←sq_abs (c^3*N^2)]
  gcongr

theorem force_size (hc : 4≤C) (hr : C^8<r) (hp : C^16*r^3<p^2) :
    1≤r ∧ 2*r≤|p| ∧ C≤|p| := by
  have u : C≤C^8 := le_self_pow₀ (by omega) (by decide)
  have v : C≤C^16 := le_self_pow₀ (by omega) (by decide)
  have s : 1≤r := by omega
  have w : (2*r)^2 < |p|^2 := by
    rw [sq_abs,mul_pow]
    refine lt_of_le_of_lt ?_ hp
    have : (2:ℤ)^2≤C^16 := by omega
    exact mul_le_mul this (pow_le_pow_right₀ s (by decide : 2≤3))
      (sq_nonneg _) (by omega)
  have g : 2*r ≤ |p| := by nlinarith only [w,abs_nonneg p,s]
  exact ⟨s,g,by omega⟩

#print axioms constants

end ThreeCubesResearch.CycloGap
