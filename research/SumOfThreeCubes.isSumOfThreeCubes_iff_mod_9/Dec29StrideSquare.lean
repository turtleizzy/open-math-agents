import Dec29StrideCarrier
import Dec29RadixFraction

/-! One rational square per column across all completions, under nonrepresentation. -/
namespace ThreeCubesResearch.Stride

open XS

variable {U a : Vec} {v : ℕ → Vec} {n : ℤ} {L : ℕ} {K : Type} [Field K] [CharZero K]
  {X Y Z : K}

def rot (v : Vec) : Vec := ![v 1,v 2,v 0]

theorem Carrier.rotate (h : Carrier U v n L X Y Z) :
    Carrier (rot U) (fun i => rot (v i)) n L Y Z X := by
  refine ⟨by linear_combination h.value,?_,?_,?_⟩
  · intro i hi
    simp [rot]
    linear_combination h.tangent i hi
  · simp [rot]
    linear_combination h.plane
  intro a b c ha
  simp [rot] at ha ⊢
  have e := h.form c a b (fun i hi => by linear_combination ha i hi)
  push_cast at e
  linear_combination e

theorem nonzero (ha : a≠0) : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 := by
  by_contra van
  push Not at van
  apply ha
  ext i
  fin_cases i <;> simp [van]

theorem Carrier.line (h : Carrier U v n L X Y Z) (ha : a≠0)
    (hv : ∀ i ≥ L, cross a (v i)=0) :
    ∃ t : K, X=U 0+a 0*t ∧ Y=U 1+a 1*t ∧ Z=U 2+a 2*t := by
  apply Radix.collinear (nonzero ha)
  · have e := h.form 0 (-a 2) (a 1)
      (fun i hi => by linear_combination cross_coord (hv i hi) 1 2)
    push_cast at e
    linear_combination e
  · have e := h.form (a 2) 0 (-a 0)
      (fun i hi => by linear_combination cross_coord (hv i hi) 2 0)
    push_cast at e
    linear_combination e
  · have e := h.form (-a 1) (a 0) 0
      (fun i hi => by linear_combination cross_coord (hv i hi) 0 1)
    push_cast at e
    linear_combination e

theorem unique_square (hn : ¬ Represented n) (U : Vec) (v : ℕ → Vec) (L : ℕ) :
    ∃ q : ℚ, ∀ {K : Type} [Field K] [CharZero K] {X Y Z : K},
      Carrier U v n L X Y Z → (q:K)=X^2 := by
  by_cases a : ∃ i ≥ L, v i ≠ 0
  · obtain ⟨i,hi,ne⟩ := a
    by_cases b : ∃ j ≥ L, cross (v i) (v j) ≠ 0
    · obtain ⟨j,hj,d⟩ := b
      refine ⟨Radix.normal (U 0) (U 1) (U 2) (v i 0) (v i 1) (v i 2)
        (v j 0) (v j 1) (v j 2) n,?_⟩
      intro K _ _ X Y Z h
      exact Radix.plane_coordinate (fun z => hn ⟨0,0,0,by simp [z]⟩)
        (nonzero d) (h.tangent i hi) (h.tangent j hj) h.plane
    push Not at b
    refine ⟨(Radix.along (U 0) (U 1) (U 2) (v i 0) (v i 1) (v i 2) n)^2,?_⟩
    intro K _ _ X Y Z h
    obtain ⟨t,hx,hy,hz⟩ := h.line ne b
    rw [Rat.cast_pow,Radix.line_coordinate hn hx hy hz (h.tangent i hi) h.value]
  push Not at a
  refine ⟨(U 0:ℚ)^2,?_⟩
  intro K _ _ X Y Z h
  have e : X=U 0 := by simpa using h.form 1 0 0 (fun i hi => by simp [a i hi])
  rw [Rat.cast_pow,Rat.cast_intCast,e]

#print axioms Carrier.rotate
#print axioms unique_square

end ThreeCubesResearch.Stride
