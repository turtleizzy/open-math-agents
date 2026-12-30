import Dec29FXUnitaryCritical
import Dec27TransferPrecision

/-! Exceptional local steps in Dec29FXUnitaryApprox.md. -/

namespace ThreeCubesResearch.FX.Unitary.Seed

abbrev F7 := ZMod 7

theorem seven_choice : ∀ a b : F7, a≠0 → b≠0 →
    (∃ u : F7, (a+b*u^2)^3=1) ∧
    (∃ u : F7, (a+b*u^2)^3= -1) := by decide +kernel

theorem seven_table : ∀ n k : F7,
    (n=3 ∧ k^3= -1) ∨ (n= -3 ∧ k^3=1) →
    let C := k^4+8*n*k
    let D := 4*(k^3-n)
    D≠0 ∧ C^3= -k^3*D^3 ∧ n+k^3= -2*k^3 := by decide +kernel

theorem three_table : ∀ a b : ZMod 9, 3*a=3 → 3*b=3 →
    ∃ u t : ZMod 9, a+3*u^2+3*t^2=b := by decide +kernel

theorem ninth_at_zero {x n : ℤ} (u : 9 ∣ n)
    (v : x≡1+n/3 [ZMOD 9]) (k : ℕ) :
    ∃ t : ℤ, x^3+t^9≡n [ZMOD (3:ℤ)^k] := by
  have h : -1 ≡ n-x^3 [ZMOD 27] := by
    obtain ⟨r,rfl⟩ := u
    obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp v.symm
    have g : x=1+3*r+9*b := by omega
    rw [g,Int.modEq_iff_dvd]
    exact ⟨-b-(r+3*b)^2-(r+3*b)^3,by ring⟩
  have l : ¬3 ∣ n-x^3 := by
    exact mt (h.of_dvd (by decide : (3:ℤ)∣27)).dvd_iff.mpr (by decide)
  obtain ⟨t,e⟩ := ResidualTransfer.ninth_three h l k
  refine ⟨-t,?_⟩
  have f := e.add_left (x^3)
  convert f using 1 <;> ring

section

variable {R : Type*} [CommRing R] {t C : R}

theorem split_value (h : 1+3*C^5*t^2=0) :
    2*C^3+3*C^2*(C^3*t)^2=C^3 ∧
    C+3*t^2*(2*C^3+3*C^2*(C^3*t)^2)^2=0 := by
  have b : 2*C^3+3*C^2*(C^3*t)^2=C^3 := by linear_combination C^3*h
  exact ⟨b,by rw [b];linear_combination C*h⟩

theorem unit_reduction (J U : R) (h : 1+3*C^5*t^2=0) :
    1+t*C*(3*C*(C^3*t)+J*C*U)=J*t*C^2*U := by
  linear_combination h

theorem orientation_root {w : R} (p : w^2+w+1=0) :
    w^2*(1+2*w)^3= -3*(1-w) := by
  linear_combination (8*w^3+4*w^2-6*w+3)*p

end

#print axioms seven_choice
#print axioms seven_table
#print axioms three_table
#print axioms ninth_at_zero
#print axioms split_value
#print axioms unit_reduction
#print axioms orientation_root

end ThreeCubesResearch.FX.Unitary.Seed
