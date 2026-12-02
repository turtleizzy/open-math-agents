module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ThreeCubesResearch.RamifiedFourLines

/-- The cube modulo nine is determined by the argument modulo three. -/
private def cube9 (x : ZMod 3) : ZMod 9 := if x=0 then 0 else if x=1 then 1 else -1

private theorem cube_mod (x : ℤ) : (x:ZMod 9)^3=cube9 (x:ZMod 3) := by
  have eq : x^3≡(x%3)^3 [ZMOD 9] := by
    apply Int.modEq_iff_dvd.2
    refine ⟨-(x/3)*((x%3)^2+3*(x/3)*(x%3)+3*(x/3)^2),?_⟩
    have h := Int.emod_add_mul_ediv x 3
    calc
      (x%3)^3-x^3=(x%3)^3-(x%3+3*(x/3))^3 := congrArg (fun y:ℤ => (x%3)^3-y^3) h.symm
      _ = _ := by ring
  have en := (ZMod.intCast_eq_intCast_iff _ _ 9).2 eq
  have er : (x:ZMod 3)=((x%3:ℤ):ZMod 3) := (ZMod.intCast_eq_intCast_iff _ _ 3).2 (by simp [Int.ModEq])
  push_cast at en
  rw [en,er]; have hl := Int.emod_nonneg x (by decide : (3:ℤ)≠0)
  have hu := Int.emod_lt_of_pos x (by decide : (0:ℤ)<3)
  have hs : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases hs with h|h|h <;> rw [h] <;> decide

set_option maxHeartbeats 2000000 in
private theorem finite : ∀ a b c e : ZMod 3,
    let D:=cube9 a+cube9 b+cube9 c+cube9 e
    (D=3 ∨ D= -3 ∨ D=4 ∨ D= -4) → ∀ i j k l : ZMod 3,
    cube9 i+cube9 j+cube9 k+cube9 l=0 →
    a^2*i+b^2*j+c^2*k+e^2*l=0 → a*i^2+b*j^2+c*k^2+e*l^2=0 →
    i=0 ∧ j=0 ∧ k=0 ∧ l=0 := by decide +kernel

/-- The three homogeneous coefficient equations for a line force every
coordinate of the integral direction to be divisible by three. -/
public theorem direction_divisible (a b c e i j k l : ℤ)
    (target : let D:ZMod 9:=a^3+b^3+c^3+e^3; D=3 ∨ D= -3 ∨ D=4 ∨ D= -4)
    (cu : i^3+j^3+k^3+l^3=0)
    (pi : a^2*i+b^2*j+c^2*k+e^2*l=0)
    (pq : a*i^2+b*j^2+c*k^2+e*l^2=0) :
    3∣i ∧ 3∣j ∧ 3∣k ∧ 3∣l := by
  dsimp only at target
  have cu' := congrArg (fun v:ℤ => (v:ZMod 9)) cu
  have pi' := congrArg (fun v:ℤ => (v:ZMod 3)) pi
  have pq' := congrArg (fun v:ℤ => (v:ZMod 3)) pq
  push_cast at cu' pi' pq' target
  simp only [cube_mod] at cu' target
  obtain ⟨hi,hj,hk,hl⟩ := finite a b c e target i j k l cu' pi' pq'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd i 3).1 hi,(ZMod.intCast_zmod_eq_zero_iff_dvd j 3).1 hj,
    (ZMod.intCast_zmod_eq_zero_iff_dvd k 3).1 hk,(ZMod.intCast_zmod_eq_zero_iff_dvd l 3).1 hl⟩

#print axioms direction_divisible
end ThreeCubesResearch.RamifiedFourLines
