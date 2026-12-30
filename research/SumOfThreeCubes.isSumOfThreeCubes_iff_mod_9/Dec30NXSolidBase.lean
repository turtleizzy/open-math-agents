import Dec30NXFCRT
import Dec29FXFixedOneWild
import Dec26TripleReciprocity
import PairSumFibers

/-! Elementary coprimality and congruence operations for the two-norm construction. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

variable {a b c d m n s : ℤ}

theorem crt (h : IsCoprime m n) (a b : ℤ) :
    ∃ x : ℤ, a ≡ x [ZMOD m] ∧ b ≡ x [ZMOD n] := by
  obtain ⟨r,s,e⟩ := h
  exact ⟨a*s*n+b*r*m,Int.modEq_iff_dvd.mpr ⟨r*(b-a),by linear_combination a*e⟩,
    Int.modEq_iff_dvd.mpr ⟨s*(a-b),by linear_combination b*e⟩⟩

theorem merge (h : IsCoprime m n) (i : a ≡ b [ZMOD m]) (j : a ≡ b [ZMOD n]) :
    a ≡ b [ZMOD m*n] := Int.modEq_iff_dvd.mpr (h.mul_dvd i.dvd j.dvd)

theorem restrict (h : IsCoprime a b) (i : c∣a) (j : d∣b) : IsCoprime c d := by
  obtain ⟨r,rfl⟩ := i
  obtain ⟨s,rfl⟩ := j
  exact h.of_mul_left_left.of_mul_right_left

theorem inverse (h : IsCoprime a m) : ∃ s : ℤ, a*s ≡ 1 [ZMOD m] := by
  obtain ⟨r,t,e⟩ := h
  exact ⟨r,Int.modEq_iff_dvd.mpr ⟨t,by linear_combination -e⟩⟩

theorem coe_inv (h : a*s ≡ 1 [ZMOD m]) : IsCoprime a m := by
  obtain ⟨t,e⟩ := h.dvd
  exact ⟨s,t,by linear_combination -e⟩

theorem cop_transfer (h : a ≡ b [ZMOD m]) (i : IsCoprime a m) : IsCoprime b m := by
  obtain ⟨s,e⟩ := inverse i
  exact coe_inv ((h.symm.mul_right s).trans e)

theorem cancel (h : IsCoprime c m) (e : c*a ≡ c*b [ZMOD m]) :
    a ≡ b [ZMOD m] := by
  apply Int.modEq_iff_dvd.mpr
  apply h.symm.dvd_of_dvd_mul_left
  rw [mul_sub]
  exact e.dvd

theorem cancel_dvd (h : c≠0) (e : c*a ≡ c*b [ZMOD m]) (i : c*n∣m) :
    a ≡ b [ZMOD n] :=
  Int.ModEq.mul_left_cancel' h (e.of_dvd i)

theorem avoid_zero (h : m≠0) (a : ℤ) : ∃ b : ℤ, a ≡ b [ZMOD m] ∧ b≠0 := by
  by_cases j : a=0
  · subst a
    exact ⟨m,Int.modEq_iff_dvd.mpr (by simp),h⟩
  exact ⟨a,Int.ModEq.refl _,j⟩

#print axioms crt
#print axioms cancel_dvd

end Solid

end ThreeCubesResearch.NX
