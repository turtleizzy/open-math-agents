module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ThreeCubesResearch.RamifiedInputFamilies

/-- All old and new coordinates for the tangent-halving family. The identity is
cleared of divisions; r and s with the same nonzero residue make the outputs integral. -/
public theorem tangent_identity {K : Type*} [CommRing K] (r s : K) :
    (r*(r^3+2*s^3))^3+(-s*(2*r^3+s^3))^3=(r^3-s^3)^3*(r^3+s^3) := by ring

public theorem tangent_pair_sum {K : Type*} [CommRing K] (r s : K) :
    r*(r^3+2*s^3)-s*(2*r^3+s^3)=(r-s)^3*(r+s) := by ring

/-- An entire progression of ratios of the integral old coordinate to d. At each
ratio this gives actual integral outputs for *every* u. -/
public theorem changing_third {K : Type*} [CommRing K] (r k u : K) :
    let L:=1+243*r^6
    let d:=6*r^2*k*L
    let w:=k*(1-27*r^3-729*r^6+2187*r^9)
    let z:= -k*(1+27*r^3-729*r^6-2187*r^9)
    let x:=r*u+k*L*(1-9*r^3)
    let y:= -r*u+k*L*(1+9*r^3)
    w^3+d*(u^2-3*d*u+9*d^2)=x^3+y^3+z^3 := by dsimp; ring

/-- Cleared coefficients for a general affine rule in the old variable u,
including the necessary identity at any one parameter. -/
public theorem affine_coefficients {K : Type*} [Field K] (u d A x y : K)
    (dn : d≠0) (quad : d=3*A^2*(x+y)) (lin : d*(2*u-3*d)=3*A*(x^2-y^2)) :
    d*(2*u-3*d)^2=3*(x+y)*(x-y)^2 := by
  have aa : A≠0 := by intro h; apply dn; simp [h] at quad; exact quad
  have s : x+y≠0 := by intro h; apply dn; simpa [h] using quad
  have three : (3:K)≠0 := by intro h; apply dn; simpa [h] using quad
  have hprod : (3*A*(x+y))*(A*(2*u-3*d)-(x-y))=0 := by
    linear_combination lin-(2*u-3*d)*quad
  have hf := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (mul_ne_zero three aa) s)
  have diff : x-y=A*(2*u-3*d) := by linear_combination -hf
  rw [diff,quad]; ring

/-- At the residue ±3 a linear repair cannot hit an integral triple at even
one primitive input. The equality is the one obtained by comparing slopes. -/
public theorem affine_residues : ∀ d u w x y z : ZMod 9,
    (u^3=1 ∨ u^3= -1) →
    d*(2*u-3*d)^2=3*(x+y)*(x-y)^2 →
    w^3+d*(u^2-3*d*u+9*d^2)=x^3+y^3+z^3 →
    (x^3+y^3+z^3≠3 ∧ x^3+y^3+z^3≠ -3) := by
  intro d u w x y z hu he ht
  have diff : ∀ a b c : ZMod 9, a^3+b^3+c^3=3 ∨ a^3+b^3+c^3= -3 → (a-b)^2=0 := by decide +kernel
  have kill : ∀ e t : ZMod 9, (t^3=1 ∨ t^3= -1) → e*(2*t-3*e)^2=0 → e=0 := by decide +kernel
  have nc : ∀ v : ZMod 9, v^3≠3 ∧ v^3≠ -3 := by decide +kernel
  constructor <;> intro bad
  all_goals
    have xzero := diff x y z (by first | exact Or.inl bad | exact Or.inr bad)
    rw [xzero,mul_zero] at he
    have dz := kill d u hu he
    simp [dz] at ht
    exact (by first | exact (nc w).1 (ht.trans bad) | exact (nc w).2 (ht.trans bad) : False)

#print axioms tangent_identity
#print axioms changing_third
#print axioms affine_coefficients
#print axioms affine_residues
end ThreeCubesResearch.RamifiedInputFamilies
