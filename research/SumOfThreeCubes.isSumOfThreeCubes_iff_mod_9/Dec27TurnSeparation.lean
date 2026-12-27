import Dec27TurnDyadic

/-! The two twists have infinitely many rational points. Neither separately
nor together with full local solubility does this force an integral match
on a specified slope. -/
namespace ThreeCubesResearch.ReciprocalPlane.Turn
open Compression

theorem twists187 : (PairSet 187).Infinite ∧ (PairSet (187^2)).Infinite := by
  constructor
  · apply infinite_pairs (X:=336491) (Y:=-149491) (Z:=57070)
    unfold Seed
    rw [Int.odd_iff,Int.odd_iff]
    decide +kernel
  · apply infinite_pairs
      (X:=10037455809870475657909421775804641025615347032509818089017333119670862676343521185006314020306704981351866130252452839516003)
      (Y:=-9948000952873652822105966788476403065821682513917720461945416034009691683212416977495866844343546476723330839583692614702987)
      (Z:=91510517444193616374612482024877451433475695739653722884538206160050081187452504180156181804933120060367221405124244766866)
    unfold Seed
    rw [Int.odd_iff,Int.odd_iff]
    decide +kernel

theorem separation (z m : ℤ) (hm : m≠0) :
    let d : ℤ := 187
    let n := z^3+d
    (PairSet d).Infinite ∧ (PairSet (d^2)).Infinite ∧
    ∃ r s t : ℤ, norm d r s t=n ∧ t≠0 ∧ s≠0 ∧ H t s d≠0 ∧
      Primitive n d m s t ∧ Everywhere d r s t d ∧
      ¬Match d r s t ∧ ∀ p q f w : ℤ, ¬Point d r s t p q f w := by
  intro d n
  obtain ⟨r,s,t,hn,ht,hs,hh,hp,he,hno⟩ := failure187 z m hm
  refine ⟨twists187.1,twists187.2,r,s,t,hn,ht,hs,hh,hp,he,?_,hno⟩
  intro h
  obtain ⟨p,q,f,w,_,hit⟩ := h.capture hs ht hh
  exact hno p q f w hit

theorem represented186 : SumOfThreeCubes.IsSumOfThreeCubes (186:ℤ) :=
  ⟨-4,5,5,by decide⟩

#print axioms separation
#print axioms represented186
end ThreeCubesResearch.ReciprocalPlane.Turn
