import Dec28SampleTransform

/-! Every admissible seed has rank nine on every set of nine distinct sample points. -/
namespace ThreeCubesResearch.SampleHeight

open NormGrid CubicBalance CubicBalance.SkewAlgebra
variable {n k C D : ℤ} {U : Vec ℤ} {P : ℕ} {r : W}

theorem normalize (s : Seed n P k C D U) :
    let e := (scaleTwo n:ℚ)
    Normal (system n C D U) ((n:ℚ)/k^3) (e/(k:ℚ)^2)
      ((k:ℚ)^36/e^18) ((k:ℚ)^24/e^12) := by
  obtain ⟨pe,pk,hN,hC,hD,hR,hS,hT⟩ := params s
  have eq := changes pe pk hN hC hD hR hS hT
  refine ⟨div_ne_zero pe (pow_ne_zero 2 pk),div_ne_zero (pow_ne_zero 36 pk) (pow_ne_zero 18 pe),
    div_ne_zero (pow_ne_zero 24 pk) (pow_ne_zero 12 pe),?_,?_,?_⟩
  · intro t
    exact (actual n C D t U).1.trans (eq t).1
  · intro t
    rw [(actual n C D t U).2.1,(eq t).2.1,(eq t).2.2]
    ring
  intro t
  rw [(actual n C D t U).2.2,(eq t).2.2]
  ring

theorem rank (s : Seed n P k C D U) (hn : n≠0) (inj : Function.Injective r) :
    (sample r (values r (system n C D U))).det≠0 :=
  Normal.full (normalize s) (regular s hn) inj

#print axioms rank

end ThreeCubesResearch.SampleHeight
