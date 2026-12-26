import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Arithmetic obstruction after elimination of the boundary Hessian.
The rational translation argument and the polynomial elimination are separate. -/

namespace ThreeCubesResearch.GeoSuffIrreducible

variable {R : Type*} [CommRing R]

def pair (a b c : R) : R := a*b+b*c+c*a
def disc (a b c : R) : R := (a+b+c)^2-4*pair a b c
def traceTerm (a b c : R) : R := (a+b+c)*disc a b c+27*a*b*c

theorem discriminant (a b c : R) :
    let u := a+b+c
    let v := pair a b c
    let w := a*b*c
    ((a-b)*(a-c)*(b-c))^2=u^2*v^2-4*v^3-4*u^3*w+18*u*v*w-27*w^2 := by
  dsimp [pair]
  ring

theorem forced_squares (a b c k : ℚ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : 2*k*(disc a b c)^2=traceTerm a b c)
    (h2 : k^2*(disc a b c)^2=3*pair a b c) :
    IsSquare (disc a b c) ∧ IsSquare (3*pair a b c) := by
  let u := a+b+c
  let v := pair a b c
  let w := a*b*c
  let d := disc a b c
  let h := 2*k*d/3
  have hv : v=3*h^2/4 := by
    dsimp [v,h,d]
    linear_combination -h2/3
  have hw : w=(3*h-u)*d/27 := by
    dsimp [w,h,u,d]
    unfold traceTerm at h1
    linear_combination -h1/27
  have hd : d=u^2-3*h^2 := by
    change u^2-4*v=_
    rw [hv]
    ring
  let X := 12*((a-b)*(a-c)*(b-c))
  let Y := (3*h+2*u)*(5*h-2*u)
  have he : X^2=Y^2*d := by
    dsimp [X,Y]
    rw [mul_pow,discriminant]
    change 12^2*(u^2*v^2-4*v^3-4*u^3*w+18*u*v*w-27*w^2)=_
    rw [hv,hw,hd]
    ring
  have hx : X ≠ 0 := mul_ne_zero (by decide) (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)) (sub_ne_zero.mpr hbc))
  have hy : Y^2 ≠ 0 := fun e => pow_ne_zero 2 hx (by rw [he,e,zero_mul])
  refine ⟨⟨X/Y,?_⟩,⟨k*d,?_⟩⟩
  · change d=_
    rw [←pow_two,div_pow,he,mul_comm, mul_div_cancel_right₀ _ hy]
  · rw [←pow_two,mul_pow]
    exact h2.symm

abbrev square9 (a : ZMod 9) : Prop := a=0 ∨ a=1 ∨ a=4 ∨ a=7

theorem square_cast (d : ℤ) (h : IsSquare (d : ℚ)) : square9 (d:ZMod 9) := by
  obtain ⟨r,hr⟩ := Rat.isSquare_intCast_iff.mp h
  rw [hr,Int.cast_mul]
  exact (show ∀ x : ZMod 9, square9 (x*x) by decide) _

set_option maxHeartbeats 1000000 in
theorem residue_certificate : ∀ x y z : ZMod 9,
    let a := x^3
    let b := y^3
    let c := z^3
    a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 →
    square9 (disc a b c) → square9 (3*pair a b c) →
    12*pair a b c*(disc a b c)^2 ≠ (traceTerm a b c)^2 := by decide

theorem obstruction (x y z : ℤ) (k : ℚ)
    (hp : (x:ZMod 9)^3 ≠ 0 ∨ (y:ZMod 9)^3 ≠ 0 ∨ (z:ZMod 9)^3 ≠ 0)
    (hxy : (x:ℚ)^3 ≠ (y:ℚ)^3) (hxz : (x:ℚ)^3 ≠ (z:ℚ)^3)
    (hyz : (y:ℚ)^3 ≠ (z:ℚ)^3) :
    let a := (x:ℚ)^3
    let b := (y:ℚ)^3
    let c := (z:ℚ)^3
    ¬ (2*k*(disc a b c)^2=traceTerm a b c ∧
       k^2*(disc a b c)^2=3*pair a b c) := by
  intro a b c h
  obtain ⟨h1,h2⟩ := h
  have sq := forced_squares a b c k hxy hxz hyz h1 h2
  have eq : 12*pair a b c*(disc a b c)^2=(traceTerm a b c)^2 := by
    rw [←h1]
    linear_combination -4*(disc a b c)^2*h2
  have ed : square9 (↑(disc (x^3) (y^3) (z^3) : ℤ) : ZMod 9) := by
    apply square_cast
    unfold disc pair
    push_cast
    exact sq.1
  have ev : square9 (↑(3*pair (x^3) (y^3) (z^3) : ℤ) : ZMod 9) := by
    apply square_cast
    unfold pair
    push_cast
    exact sq.2
  have ei : 12*pair (x^3) (y^3) (z^3)*(disc (x^3) (y^3) (z^3))^2=
      (traceTerm (x^3) (y^3) (z^3))^2 := by
    apply Int.cast_injective (α := ℚ)
    unfold traceTerm disc pair
    push_cast
    exact eq
  have ez := congrArg (fun t : ℤ => (t:ZMod 9)) ei
  unfold disc pair at ed
  unfold pair at ev
  unfold traceTerm disc pair at ez
  push_cast at ed ev ez
  exact residue_certificate x y z hp ed ev ez

#print axioms discriminant
#print axioms forced_squares
#print axioms square_cast
#print axioms residue_certificate
#print axioms obstruction

end ThreeCubesResearch.GeoSuffIrreducible
