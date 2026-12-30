import Dec30LBThin
import Dec30QCLocalClassify

/-! A nonrepresented critical row has an irrational gradient outside every finite set of primes. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

variable {n : ℤ} {T : ℕ → Vec}
open DyadicCount RootBarrier

open QC SumOfThreeCubes
attribute [local instance] Rotor.threeSize

theorem has_active (f : QC.Return.Free T s) : active (gradients T) s := by
  intro W n
  obtain ⟨i,h⟩ := exists_coord n
  fin_cases i
  · obtain ⟨k,t⟩ := f ![-W 1,W 0,0] (fun e => h (congrFun e 1))
    refine ⟨k,fun e => t ?_⟩
    have u := e 0 1
    simp only [gradients,Grad,Nat.cast_pow] at u
    simp [polar,QC.Return.atDepth]
    convert u using 1
    ring
  · obtain ⟨k,t⟩ := f ![0,-W 2,W 1] (fun e => h (congrFun e 2))
    refine ⟨k,fun e => t ?_⟩
    have u := e 1 2
    simp only [gradients,Grad,Nat.cast_pow] at u
    simp [polar,QC.Return.atDepth]
    convert u using 1
    ring
  obtain ⟨k,t⟩ := f ![W 2,0,-W 0] (fun e => h (congrFun e 0))
  refine ⟨k,fun e => t ?_⟩
  have u := e 2 0
  simp only [gradients,Grad,Nat.cast_pow] at u
  simp [polar,QC.Return.atDepth]
  convert u using 1
  ring

theorem three_above (M : ℕ) : ∃ B : Rotor.Base, ∀ i, M < B.p i := by
  obtain ⟨p,a,u⟩ := Nat.exists_infinite_primes (M+3)
  obtain ⟨r,b,v⟩ := Nat.exists_infinite_primes (p+1)
  obtain ⟨s,c,w⟩ := Nat.exists_infinite_primes (r+1)
  refine ⟨⟨![p,r,s],?_,?_,?_⟩,?_⟩
  · intro i;fin_cases i
    · exact u
    · exact v
    · exact w
  · intro i;fin_cases i
    · exact Nat.odd_iff.mpr (u.eq_two_or_odd.resolve_left (by omega))
    · exact Nat.odd_iff.mpr (v.eq_two_or_odd.resolve_left (by omega))
    · exact Nat.odd_iff.mpr (w.eq_two_or_odd.resolve_left (by omega))
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
  intro i;fin_cases i <;> simp <;> omega

theorem active_above (row : Row n T) (slow : Slow 1 3 T)
    (no : ¬ IsSumOfThreeCubes n) (M : ℕ) :
    ∃ s : ℕ, M < s ∧ s.Prime ∧ active (gradients T) s := by
  obtain ⟨B,t⟩ := three_above M
  obtain ⟨j,_,f⟩ := QC.Local.exceptional row slow no B
  exact ⟨B.p j,t j,B.prime j,has_active f⟩

#print axioms active_above

end
end ThreeCubesResearch.LB
