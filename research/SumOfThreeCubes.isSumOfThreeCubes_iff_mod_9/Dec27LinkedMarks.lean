import Dec27Linked

/-! Parity of the slope, integral test rows, and a family on level two. -/
namespace ThreeCubesResearch.Linked
open NormGrid GUMoving EisensteinResidual QuadraticAlgebra

private theorem odd_cast {n : ℤ} (h : Odd n) : (n:ZMod 2)=1 := by
  have e : n ≡ 1 [ZMOD (↑(2:ℕ):ℤ)] := Int.odd_iff.mp h
  simpa using (ZMod.intCast_eq_intCast_iff n 1 2).mpr e

set_option maxHeartbeats 1400000 in
theorem parity {n s : ℤ} (hn : Odd n) (hs : Odd s) (B C : V) :
    (P n s B C).s ≡ (P n s B C).t [ZMOD 2] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
  simp only [P, col, NormGrid.mul, R, psi, polar, pair, sc, norm_formula]
  push_cast
  rw [odd_cast hn, odd_cast hs]
  generalize (B.r:ZMod 2)=a, (B.s:ZMod 2)=b, (B.t:ZMod 2)=c,
    (C.r:ZMod 2)=d, (C.s:ZMod 2)=e, (C.t:ZMod 2)=f
  clear hn hs
  decide +revert +kernel

theorem even_of_odd {plain : Bool} {n s : ℤ} {B C : V} (hn : Odd n)
    (h : Row plain n s B C) : Even s := by
  rcases Int.even_or_odd s with he | ho
  · exact he
  have h2 := parity hn ho B C
  rw [h.1, h.2.1] at h2
  exact False.elim ((by decide : ¬ (1:ℤ) ≡ 0 [ZMOD 2]) h2)

theorem zero_level : Row true 0 (-1) ⟨0,-1,1⟩ ⟨1,0,0⟩ := by
  unfold Row
  decide +kernel

theorem nine_level : Row true 9 (-4) ⟨0,2,1⟩ ⟨1,0,0⟩ := by
  unfold Row
  decide +kernel

theorem sixty_three_level : Row true 63 (-16) ⟨0,-4,-1⟩ ⟨-1,0,0⟩ := by
  unfold Row
  decide +kernel

theorem two_level (h : ℤ) :
    let B : V := ⟨-1,-h,0⟩
    let C : V := ⟨0,1,0⟩
    Row false 2 (2*h) B C ∧
    pairX false 2 (2*h) B C = 1+6*h^3 ∧
    pairY false 2 (2*h) B C = 1-6*h^3 ∧
    -(P 2 (2*h) B C).r = -6*h^2 := by
  dsimp only
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;>
    simp only [P,col,NormGrid.mul,R,psi,polar,pair,sc,norm_formula,
      bal,pairX,pairY,Bool.false_eq_true,↓reduceIte,X,Y,mix,delta,N] <;> ring

#print axioms even_of_odd
#print axioms two_level
end ThreeCubesResearch.Linked
