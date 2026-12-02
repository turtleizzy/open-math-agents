import SecantsAtThree

/-! For targets congruent to ±3 modulo 9, two parallel rational tangent planes
that each contain a point integral at three have the same point of tangency. -/
namespace ThreeCubesResearch.ParallelTangentCenters

open CubicPath

private def red : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide : 3∣9) (ZMod 3)

private theorem finite_form : ∀ a b c : ZMod 9,
    (a^3+b^3+c^3=3 ∨ a^3+b^3+c^3=6) →
    red a≠0 ∧ red b=red a ∧ red c=red a := by decide +kernel

private theorem unit_d : ∀ n d : ZMod 9, (n=3 ∨ n=6) → red d≠0 →
    n*d^3=3 ∨ n*d^3=6 := by decide

private theorem signs {n : ℤ} (hn : n ≡ 3 [ZMOD 9] ∨ n ≡ 6 [ZMOD 9])
    {P : Point ℤ} (hp : On n P) (pd : ¬3∣P 3) :
    (P 0 : ZMod 3)≠0 ∧ (P 1 : ZMod 3)=(P 0 : ZMod 3) ∧ (P 2 : ZMod 3)=(P 0 : ZMod 3) := by
  have h9 : (n:ZMod 9)=3 ∨ (n:ZMod 9)=6 := by
    rcases hn with h|h
    · exact .inl ((ZMod.intCast_eq_intCast_iff _ _ 9).2 h)
    · exact .inr ((ZMod.intCast_eq_intCast_iff _ _ 9).2 h)
  have hd : red (P 3:ZMod 9)≠0 := by
    rw [map_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr pd
  have e := congrArg (fun z : ℤ => (z:ZMod 9)) hp
  push_cast at e
  have h := unit_d _ _ h9 hd
  rw [←e] at h
  simpa only [map_intCast] using finite_form _ _ _ h

private theorem unsign {x y : ℤ} (s : x^2=y^2) (eq : (x:ZMod 3)=(y:ZMod 3)) (ux : (x:ZMod 3)≠0) : x=y := by
  have h : (x-y)*(x+y)=0 := by linear_combination s
  rcases mul_eq_zero.mp h with hx|hx
  · exact sub_eq_zero.mp hx
  · have e := congrArg (fun z : ℤ => (z:ZMod 3)) hx
    push_cast at e
    rw [←eq] at e
    exact False.elim (mul_ne_zero (by decide : (2:ZMod 3)≠0) ux (by linear_combination e))

/-- The two minors involving coordinate zero suffice because both centers are units
there. The conclusion gives equality of all three affine coordinates. -/
theorem equal_center {n : ℤ} (hn : n ≡ 3 [ZMOD 9] ∨ n ≡ 6 [ZMOD 9]) (nz : n≠0)
    {P Q : Point ℤ} (hp : On n P) (hq : On n Q) (pd : ¬3∣P 3) (qd : ¬3∣Q 3)
    (s1 : (P 0*Q 1)^2=(Q 0*P 1)^2) (s2 : (P 0*Q 2)^2=(Q 0*P 2)^2) :
    P 0*Q 3=Q 0*P 3 ∧ P 1*Q 3=Q 1*P 3 ∧ P 2*Q 3=Q 2*P 3 := by
  obtain ⟨pu,px,py⟩ := signs hn hp pd
  obtain ⟨qu,qx,qy⟩ := signs hn hq qd
  have l1 := unsign s1 (by push_cast; rw [px,qx]; ring) (by push_cast; rw [qx]; exact mul_ne_zero pu qu)
  have l2 := unsign s2 (by push_cast; rw [py,qy]; ring) (by push_cast; rw [qy]; exact mul_ne_zero pu qu)
  have c1 := congrArg (fun z : ℤ => z^3) l1
  have c2 := congrArg (fun z : ℤ => z^3) l2
  have cubes : (P 0*Q 3)^3*n=(Q 0*P 3)^3*n := by
    unfold On at hp hq
    linear_combination (Q 0)^3*hp-(P 0)^3*hq+c1+c2
  have l0 := (show Odd 3 from ⟨1,rfl⟩).pow_injective (mul_right_cancel₀ nz cubes)
  have pn : P 0≠0 := fun z => pu (by simp [z])
  refine ⟨l0,mul_left_cancel₀ pn ?_,mul_left_cancel₀ pn ?_⟩
  · linear_combination (P 1)*l0-(P 3)*l1
  · linear_combination (P 2)*l0-(P 3)*l2

/-- The centers themselves need not have been chosen integral at three. The
existence of the indicated finite points of each tangent section supplies that. -/
theorem from_tangent_points {n : ℤ} (hn : n ≡ 3 [ZMOD 9] ∨ n ≡ 6 [ZMOD 9]) (nz : n≠0)
    {P Q R S : Point ℤ} (hp : On n P) (hq : On n Q) (hr : On n R) (hs : On n S)
    (primitiveP : ¬3∣P 0 ∨ ¬3∣P 1 ∨ ¬3∣P 2) (primitiveQ : ¬3∣Q 0 ∨ ¬3∣Q 1 ∨ ¬3∣Q 2)
    (rd : ¬3∣R 3) (sd : ¬3∣S 3) (tanP : mix n P R=0) (tanQ : mix n Q S=0)
    (s1 : (P 0*Q 1)^2=(Q 0*P 1)^2) (s2 : (P 0*Q 2)^2=(Q 0*P 2)^2) :
    P 0*Q 3=Q 0*P 3 ∧ P 1*Q 3=Q 1*P 3 ∧ P 2*Q 3=Q 2*P 3 := by
  apply equal_center hn nz hp hq _ _ s1 s2
  · exact fun h => SecantsAtThree.unit_polar hn hp hr h primitiveP rd (tanP ▸ dvd_zero _)
  · exact fun h => SecantsAtThree.unit_polar hn hq hs h primitiveQ sd (tanQ ▸ dvd_zero _)

#print axioms from_tangent_points
end ThreeCubesResearch.ParallelTangentCenters
