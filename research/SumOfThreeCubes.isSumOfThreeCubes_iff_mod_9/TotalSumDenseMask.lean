import TotalSumSpectralStrip

/-! Algebra and the signed finite transfer for the dense periodic
weight on ordinary rational points near the Fermat boundary. -/
namespace ThreeCubesResearch.TotalSumDenseMask
open ThreeCubesResearch.TotalSumSpectralStrip

def H {R : Type*} [CommRing R] (s x n : R) := 4*(n-x^3)-(s-x)^3
def D {R : Type*} [CommRing R] (s x n : R) := 3*(s-x)*H s x n

theorem discriminant {R : Type*} [CommRing R] (s x y : R) :
    D s x (cubic s x y)=(3*(s-x)*(2*y-(s-x)))^2 := by
  unfold D H cubic
  ring

theorem separations {R : Type*} [CommRing R] (s x n j : R) :
    H s x (n+j)-H s x n=4*j ∧ H s s n=4*(n-s^3) ∧
    H s (-s) n=4*(n-s^3) ∧ 9*H (3*s) s n=4*(9*n-(3*s)^3) := by
  unfold H
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem derivative_form {R : Type*} [CommRing R] (s x : R) :
    -12*x^2+3*(s-x)^2=3*(s+x)*(s-3*x) := by ring

theorem candidate_nonpositive {I : Type*} [DecidableEq I] (J : Finset I)
    (weight : I → ℝ) (C : ℝ) (j : I) (hj : j∈J) (eq : weight j=C)
    (hn : ∀ i∈J, 0≤weight i) : C-∑ i∈J,weight i≤0 := by
  have h := Finset.single_le_sum hn hj
  linarith

theorem positive_recovers {A I : Type*} [DecidableEq I] (candidates : Finset A)
    (shifts : Finset I) (target : A → Prop) (J : A → I) (geom C : A → ℝ)
    (test : A → I → ℝ) (pos : ∀ a∈candidates, 0≤geom a)
    (joint : ∀ a∈candidates, ∀ j∈shifts, 0≤test a j)
    (covered : ∀ a∈candidates, ¬target a → J a∈shifts ∧ test a (J a)=C a)
    (gain : 0<∑ a∈candidates,geom a*(C a-∑ j∈shifts,test a j)) :
    ∃ a∈candidates,target a := by
  by_contra! absent
  apply (not_lt_of_ge (Finset.sum_nonpos (fun a ha =>
    mul_nonpos_of_nonneg_of_nonpos (pos a ha)
      (candidate_nonpositive shifts (test a) (C a) (J a)
        (covered a ha (absent a ha)).1 (covered a ha (absent a ha)).2 (joint a ha))))) gain

end ThreeCubesResearch.TotalSumDenseMask
#print axioms ThreeCubesResearch.TotalSumDenseMask.discriminant
#print axioms ThreeCubesResearch.TotalSumDenseMask.separations
#print axioms ThreeCubesResearch.TotalSumDenseMask.derivative_form
#print axioms ThreeCubesResearch.TotalSumDenseMask.candidate_nonpositive
#print axioms ThreeCubesResearch.TotalSumDenseMask.positive_recovers
