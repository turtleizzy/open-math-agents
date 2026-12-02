import UniformFiberData

namespace ThreeCubesResearch.UniformFiberBezout

set_option maxRecDepth 100000
set_option maxHeartbeats 1200000

private theorem row7 : ∀ i x, correct 7 i (sample x)=true := by decide +kernel
private theorem row8 : ∀ i x, correct 8 i (sample x)=true := by decide +kernel
private theorem row9 : ∀ i x, correct 9 i (sample x)=true := by decide +kernel
private theorem row10 : ∀ i x, correct 10 i (sample x)=true := by decide +kernel
private theorem row11 : ∀ i x, correct 11 i (sample x)=true := by decide +kernel
private theorem row12 : ∀ i x, correct 12 i (sample x)=true := by decide +kernel
private theorem row13 : ∀ i x, correct 13 i (sample x)=true := by decide +kernel

private theorem valid (j : Fin 14) : ∀ i x, correct j i (sample x)=true := by
  fin_cases j
  · exact first_seven 0
  · exact first_seven 1
  · exact first_seven 2
  · exact first_seven 3
  · exact first_seven 4
  · exact first_seven 5
  · exact first_seven 6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13

theorem coprime (j : Fin 14) (i : Fin 3) :
    IsCoprime (positiveDegreeForm (point j) (omitZero j) i.castSucc)
      (positiveDegreeForm (point j) (omitZero j) 3) :=
  coprime_of_row j i (valid j i)

#print axioms coprime
end ThreeCubesResearch.UniformFiberBezout
