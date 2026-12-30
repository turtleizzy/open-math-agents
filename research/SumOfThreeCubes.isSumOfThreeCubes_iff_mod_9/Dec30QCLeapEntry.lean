import Dec30QCLeapLate

/-! The first occurrence of the terminal normal either begins the run or occurs at an exact intersection. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def Entry (T : ℕ → Vec) (p a I r q j : ℕ) (W V : Vec) :=
  j=start I a ∨ On T r q W V (atDepth T p j)

theorem Axis.entry (e : Axis n T p b a I r q W V) :
    ∃ j U Y, Dust T p b a I j U ∧ Dust T p b a I (limit I a) Y ∧
      cross U Y=0 ∧ Entry T p a I r q j W V := by
  classical
  obtain ⟨Y,y⟩ := e.dust (by unfold start limit;omega : start I a ≤ limit I a) le_rfl
  have s : ∃ j U, Dust T p b a I j U ∧ cross U Y=0 := ⟨_,Y,y,diag Y⟩
  let j := Nat.find s
  obtain ⟨U,x,k⟩ := Nat.find_spec s
  refine ⟨j,U,Y,x,y,k,?_⟩
  by_cases h : j=start I a
  · exact Or.inl h
  have l : start I a ≤ j := x.low
  have t : j ≤ limit I a := x.high
  obtain ⟨Z,d⟩ := e.dust (by omega : start I a ≤ j-1) (by omega)
  have z : cross Z U ≠ 0 := by
    intro v
    exact Nat.find_min s (by change j-1 < j;omega) ⟨Z,d,along x.thin.nz v k⟩
  have u : Dust T p b a I (j-1+1) U := by rw [show j-1+1=j by omega];exact x
  have w := e.switch d u z
  rw [show j-1+1=j by omega] at w
  exact Or.inr w

def cutAt (I a j : ℕ) := if j=start I a then depth I a else j

def half (I a j : ℕ) := (a+size I a j+1)/2

theorem cutAt_size (l : start I a ≤ j) (p : 0 < a) :
    cutAt I a j ≤ 2*j ∧ a+half I a j+3 < cutAt I a j ∧
      a+size I a j ≤ half I a j*2 := by
  unfold cutAt half size depth
  split <;> unfold start at * <;> omega

#print axioms Axis.entry
#print axioms cutAt_size
end
end Leap

end ThreeCubesResearch.QC
