import Dec27CyDense

/-! Permutation of residue classes for a function with a fixed unit divided difference modulo q. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

variable {b q : ℤ} {f : ℤ → ℤ}

structure UnitStep (q b : ℤ) (f : ℤ → ℤ) : Prop where
  unit : IsCoprime b q
  step : ∀ t u, ∃ c, f t-f u=(t-u)*(b+q*c)

theorem UnitStep.all (h : UnitStep q b f) (v : ℤ) (k : ℕ) :
    ∃ t, q^k∣f t-v := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨t,w,hw⟩ := ih
    obtain ⟨p,a,ha⟩ := h.unit
    obtain ⟨c,hc⟩ := h.step (t-q^k*w*p) t
    exact ⟨t-q^k*w*p,w*(a-p*c),by rw [pow_succ];linear_combination hc+hw-q^k*w*ha⟩

theorem UnitStep.same (h : UnitStep q b f) (t u : ℤ) (k : ℕ) :
    f t ≡ f u [ZMOD q^k] ↔ t ≡ u [ZMOD q^k] := by
  obtain ⟨c,hc⟩ := h.step u t
  have cp : IsCoprime (b+q*c) q := by
    obtain ⟨p,a,ha⟩ := h.unit
    exact ⟨p,a-p*c,by linear_combination ha⟩
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,hc]
  exact ⟨cp.symm.pow_left.dvd_of_dvd_mul_right,fun d => dvd_mul_of_dvd_left d _⟩

#print axioms UnitStep.all
#print axioms UnitStep.same

end
end ThreeCubesResearch.CycleMatrix
