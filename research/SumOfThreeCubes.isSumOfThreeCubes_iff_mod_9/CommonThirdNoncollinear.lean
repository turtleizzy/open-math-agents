import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-! A restriction on three points with one shared third coordinate. On 114, an
integral denominator at 3 prevents three distinct ordered pairs on a single line. -/

namespace ThreeCubesResearch.CommonThirdNoncollinear

private theorem scaled_zero (a : ℤ) :
    (3:ZMod 9)*(a:ZMod 9)=0 ↔ (a:ZMod 3)=0 := by
  rw [show (3:ZMod 9)*(a:ZMod 9)=((3*a:ℤ):ZMod 9) by push_cast; rfl,
    ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd]
  omega

private theorem residues {a b z d : ℤ} (eq : a^3+b^3+z^3=114*d^3) (unit : ¬3∣d) :
    (a : ZMod 3)=z ∧ (b : ZMod 3)=z ∧ (z : ZMod 3)≠0 := by
  have check : ∀ x y z d : ZMod 9, 3*d≠0 → x^3+y^3+z^3=114*d^3 →
      3*x=3*z ∧ 3*y=3*z ∧ 3*z≠0 := by decide +kernel
  have ac := check a b z d ((scaled_zero d).not.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mpr unit)) (by
      have ce := congrArg (fun k : ℤ => (k:ZMod 9)) eq
      push_cast at ce
      exact ce)
  have lift {x : ℤ} (h : (3:ZMod 9)*x=3*z) : (x:ZMod 3)=z := by
    have t := (scaled_zero (x-z)).mp (by push_cast; linear_combination h)
    push_cast at t
    exact sub_eq_zero.mp t
  exact ⟨lift ac.1,lift ac.2.1,(scaled_zero z).not.mp ac.2.2⟩

/-- An integer direction with at least one component prime to three cannot contain
three different points of the binary cubic obtained by fixing the third numerator.
A primitive integer direction exists for every rational line through distinct lattice points. -/
theorem no_three_on_line {a b z d u v r s : ℤ} (hd : ¬3∣d) (prim : ¬(3∣u ∧ 3∣v))
    (hr : r≠0) (hs : s≠0) (hrs : r≠s) (h0 : a^3+b^3+z^3=114*d^3)
    (h1 : (a+u*r)^3+(b+v*r)^3+z^3=114*d^3)
    (h2 : (a+u*s)^3+(b+v*s)^3+z^3=114*d^3) : False := by
  obtain ⟨az,bz,zu⟩ := residues h0 hd
  have divpar {t : ℤ} (h : (a+u*t)^3+(b+v*t)^3+z^3=114*d^3) : 3∣t := by
    obtain ⟨hz,hv,_⟩ := residues h hd
    push_cast at hz hv
    rw [az] at hz
    rw [bz] at hv
    by_contra nt
    have nn := (ZMod.intCast_zmod_eq_zero_iff_dvd t 3).not.mpr nt
    apply prim
    constructor
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      exact (mul_eq_zero.mp (show (u:ZMod 3)*t=0 by linear_combination hz)).resolve_right nn
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      exact (mul_eq_zero.mp (show (v:ZMod 3)*t=0 by linear_combination hv)).resolve_right nn
  let A := u^3+v^3
  let B := a*u^2+b*v^2
  let C := a^2*u+b^2*v
  have root {t : ℤ} (nt : t≠0) (h : (a+u*t)^3+(b+v*t)^3+z^3=114*d^3) :
      A*t^2+3*B*t+3*C=0 := by
    apply (mul_eq_zero.mp (show t*(A*t^2+3*B*t+3*C)=0 by
      dsimp [A,B,C]; linear_combination h-h0)).resolve_left nt
  have fr := root hr h1
  have fs := root hs h2
  have eB : A*(r+s)+3*B=0 := by
    apply (mul_eq_zero.mp (show (r-s)*(A*(r+s)+3*B)=0 by
      linear_combination fr-fs)).resolve_left (sub_ne_zero.mpr hrs)
  have eC : 3*C=A*r*s := by linear_combination fr-r*eB
  obtain ⟨x,hx⟩ := divpar h1
  obtain ⟨y,hy⟩ := divpar h2
  rw [hx,hy] at eB eC
  have c0 : C=3*A*x*y := by
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination eC
  have b0 : B= -A*(x+y) := by
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination eB
  have cz : (a:ZMod 3)^2*u+(b:ZMod 3)^2*v=0 := by
    have cast := congrArg (fun k:ℤ => (k:ZMod 3)) c0
    dsimp [A,C] at cast
    push_cast at cast
    simpa [show (3:ZMod 3)=0 by decide] using cast
  have bu : (a:ZMod 3)*u^2+(b:ZMod 3)*v^2= -((u:ZMod 3)^3+v^3)*(x+y) := by
    change a*u^2+b*v^2= -(u^3+v^3)*(x+y) at b0
    have ce := congrArg (fun k : ℤ => (k:ZMod 3)) b0
    push_cast at ce
    exact ce
  have check : ∀ a u v w : ZMod 3, a≠0 → a^2*u+a^2*v=0 →
      a*u^2+a*v^2= -(u^3+v^3)*w → u=0 ∧ v=0 := by decide +kernel
  rw [az,bz] at cz bu
  obtain ⟨hU,hV⟩ := check z u v (x+y) zu cz bu
  exact prim ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hU,(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hV⟩

#print axioms no_three_on_line
end ThreeCubesResearch.CommonThirdNoncollinear
