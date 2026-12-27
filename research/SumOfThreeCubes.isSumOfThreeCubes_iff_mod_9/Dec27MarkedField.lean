import Dec27GECoset
import Dec27CRLift
import Dec27DicksonWindow

/-! Ordinary primes for a split cubic with both factors units. -/
namespace ThreeCubesResearch.MarkedShift

open Dec27GE GUCone.Approx CubicReturn.Line
variable {p : ℕ} [Fact p.Prime]

private theorem weighted (n : ZMod p) (hp : 23 ≤ p) :
    ∃ t u v : ZMod p, t ≠ 0 ∧ u*v ≠ 0 ∧ t^3+u*v*(u+v)=n := by
  have h : (2:ZMod p)^3 ≠ 1 := by
    intro e
    have z : ((7:ℕ):ZMod p)=0 := by
      norm_num
      linear_combination e
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0<7) (by omega : 7<p)
      ((CharP.cast_eq_zero_iff (ZMod p) p 7).mp z)
  have h2 : (2:ZMod p) ≠ 0 := fun e => by
    have hz : ((2:ℕ):ZMod p)=0 := by simpa using e
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)
      ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp hz)
  obtain ⟨t,ht,hu⟩ : ∃ t : ZMod p, t ≠ 0 ∧ n-t^3 ≠ 0 := by
    by_cases e : n=1
    · exact ⟨2,h2,sub_ne_zero.mpr (by rw [e];exact Ne.symm h)⟩
    exact ⟨1,one_ne_zero,by simpa using sub_ne_zero.mpr e⟩
  obtain ⟨x,y,hx,hy,he⟩ := weighted_unit_cubes hp one_ne_zero hu
  refine ⟨t,x^2/y,y^2/x,ht,mul_ne_zero (div_ne_zero (pow_ne_zero 2 hx) hy)
    (div_ne_zero (pow_ne_zero 2 hy) hx),?_⟩
  rw [show x^2/y*(y^2/x)*(x^2/y+y^2/x) = x^3+y^3 by field_simp]
  linear_combination he

set_option maxHeartbeats 1600000 in
theorem good_field (hp : 5≤p) (n : ZMod p) :
    ∃ t u v : ZMod p, t ≠ 0 ∧ u*v ≠ 0 ∧ t^3+u*v*(u+v)=n := by
  by_cases h : 23 ≤ p
  · exact weighted n h
  have pr : p.Prime := Fact.out
  have e : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
    interval_cases p <;> first | decide | exact (by decide : ¬ Nat.Prime _) pr | norm_num at pr
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +revert +kernel

#print axioms good_field
end ThreeCubesResearch.MarkedShift
