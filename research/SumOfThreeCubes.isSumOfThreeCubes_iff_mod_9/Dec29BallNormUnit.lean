import Dec29BallNormWeights
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-! Valuations for unit levels and the two tests on a plane over the field with three elements. -/
namespace ThreeCubesResearch.BallNorm

open ThreeCubesResearch.MapThree

theorem unit_degree {n i r k : ℤ} (hi : 0 ≤ i) (hr : 0 ≤ r)
    (hk : k ≤ i) (hs : k ≤ 2)
    (hw : 0 ≤ weight 0 0 i r k 2 n) :
    0 ≤ n ∧ (n=0 → i+r ≤ 2) := by
  unfold weight at hw
  simp only [zero_mul,sub_zero] at hw
  omega

theorem unit_total {n i r k : ℤ} (hi : 0 ≤ i) (hr : 0 ≤ r)
    (hk : k ≤ i) (hl : 0 ≤ k)
    (hw : -2 ≤ weight 0 0 i r k 0 n) :
    0 ≤ n ∧ (n=0 → r=0 ∧ (i=0 ∧ k=0 ∨ i=1 ∧ k=1)) := by
  unfold weight at hw
  simp only [zero_mul,sub_zero] at hw
  omega

theorem plane_range (x y z : ZMod 3) (h : x+y+z=1) :
    (x+y)*(y+z)*(z+x)=0 ∨ (x+y)*(y+z)*(z+x)=1 := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> revert h <;> decide

theorem shift_zero {c : ZMod 3}
    (h : ∀ x y z : ZMod 3, x+y+z=1 →
      ∃ a b d : ZMod 3, a+b+d=1 ∧
        (a+b)*(b+d)*(d+a)=(x+y)*(y+z)*(z+x)+c) : c=0 := by
  obtain ⟨a,b,d,h1,r1⟩ := h 1 0 0 (by decide)
  obtain ⟨u,v,w,h2,r2⟩ := h (-1) (-1) 0 (by decide)
  have l1 := plane_range a b d h1
  have l2 := plane_range u v w h2
  rw [r1] at l1
  rw [r2] at l2
  simp only [zero_add, mul_zero, zero_mul] at l1
  rcases l1 with hc|hc
  · exact hc
  rw [hc] at l2
  exact absurd l2 (by decide)

theorem total_identity {R : Type*} [CommRing R] (x y z : R) :
    x^3+y^3+z^3=(x+y+z)^3-3*((x+y)*(y+z)*(z+x)) := by ring

#print axioms unit_degree
#print axioms unit_total
#print axioms plane_range
#print axioms shift_zero
#print axioms total_identity

end ThreeCubesResearch.BallNorm
