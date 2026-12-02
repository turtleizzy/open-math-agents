import SectionFibers

/-! For each of the five rational sections, specialization modulo 101
certifies that the two-parameter secant meets each coordinate line at
infinity at only finitely many parameter pairs in characteristic zero. -/

namespace ThreeCubesResearch.CheckedSectionFibers

open SectionExpressions SectionFibers CubicPath

open SeedCoefficients (rows)

private def parameter (j : Fin 5) (second : Bool) : F :=
  if second then ![2,1,2,1,1] j else 1

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
private theorem certificate (j : Fin 5) (second : Bool) (i : Fin 3) :
    fiberCheck second (parameter j second) (secant (rows j) i.castSucc)
      (secant (rows j) 3)=true := by
  fin_cases j <;> cases second <;> fin_cases i <;> decide +kernel

theorem finite_bad {K : Type*} [Field K] [CharZero K] (j : Fin 5) :
    {w : K × K | ∃ i : Fin 3,
      (secant (rows j) i.castSucc).value w.1 w.2=0 ∧
      (secant (rows j) 3).value w.1 w.2=0}.Finite := by
  have fin (i : Fin 3) := finite_common (K:=K) (secant (rows j) i.castSucc) (secant (rows j) 3)
    (fun second => ⟨parameter j second,certificate j second i⟩)
  simpa only [Set.iUnion_ofPred] using Set.finite_iUnion fin

end ThreeCubesResearch.CheckedSectionFibers
