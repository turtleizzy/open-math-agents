import PairSumFibers
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! The monic cubic on the original ordered surface in direction (1,1,-1). -/
namespace ThreeCubesResearch.MonicLineCubicFields

variable {R : Type*} [CommRing R]

def level (r v t : R) := t^3-6*r*v*t+3*r*v*(r+v)

def mirror (n r v : R) := (n-3*r*v*(r+v))^2-32*r^3*v^3

theorem coordinate_level (r v t : R) :
    (t-r)^3+(t-v)^3+(r+v-t)^3=level r v t := by unfold level; ring

theorem integral_iff (n : ℤ) :
    (∃ x y z : ℤ, x^3+y^3+z^3=n) ↔ ∃ r v t : ℤ, level r v t=n := by
  constructor
  · rintro ⟨x,y,z,h⟩
    exact ⟨y+z,x+z,x+y+z,by unfold level; linear_combination h⟩
  · rintro ⟨r,v,t,h⟩
    exact ⟨t-r,t-v,r+v-t,(coordinate_level r v t).trans h⟩

theorem root_factor (r v t w : R) :
    level r v (t+w)-level r v t=w*(w^2+3*t*w+(3*t^2-6*r*v)) := by
  unfold level; ring

theorem branch_at_root (r v t : R) :
    -27*mirror (level r v t) r v=(3*(8*r*v-t^2))*(3*t^2-6*r*v)^2 := by
  unfold mirror level; ring

theorem branch_quartic (n r v : R) :
    mirror n r v = 9*r^2*v^4-14*r^3*v^3+(9*r^4-6*n*r)*v^2-6*n*r^2*v+n^2 := by
  unfold mirror; ring

theorem critical_parameter {n r v t : R} (h : level r v t=n) (d : t^2=2*r*v) :
    3*t^4-8*r*t^3+6*r^2*t^2-4*r*n=0 := by
  unfold level at h
  linear_combination 4*r*h + (3*t^2-12*r*t+6*r^2+6*r*v)*d

theorem critical_inverse {n r v : R} (w : mirror n r v=0) :
    (n-3*r*v*(r+v))^2=2*r*v*(4*r*v)^2 := by
  unfold mirror at w; linear_combination w

theorem near_square (n r v : R) :
    729*mirror n r v-(81*r*v^2-63*r^2*v+16*r^3-27*n)^2 =
      32*r^2*(9*(7*r^3-27*n)*v+r*(27*n-8*r^3)) := by
  unfold mirror; ring

theorem three_scale {r v k j : R} (h : 3*j=r*v*(r+v)-k) (s : R) :
    level r v (3*s)-3*k=9*(3*s^3-2*r*v*s+j) := by
  unfold level; linear_combination -3*h

open Polynomial

theorem rational_root_integer (n r v : ℤ) (t : ℚ) (h : level (r:ℚ) v t=n) :
    ∃ a : ℤ, t=a ∧ level r v a=n := by
  let f : ℤ[X] := X^3-C (6*r*v)*X+C (3*r*v*(r+v)-n)
  have root : f.aeval t=0 := by
    simp [f,map_ofNat]
    unfold level at h
    linear_combination h
  obtain ⟨a,ha,_⟩ := exists_integer_of_is_root_of_monic (show f.Monic by dsimp [f]; monicity!) root
  change t=(a:ℚ) at ha
  refine ⟨a,ha,?_⟩
  rw [ha] at h
  unfold level at h ⊢
  exact_mod_cast h

theorem three_root (r v k j : ℤ)
    (h : 3*j=r*v*(r+v)-k) (unit : (r:ZMod 3)*v=1) :
    ∃ t : ℤ_[3], level (r:ℤ_[3]) v t=3*k ∧ PadicInt.toZMod t=0 := by
  let f : ℤ[X] := 3*X^3-C (2*r*v)*X+C j
  have ev : ((f.eval (-j):ℤ):ZMod 3)=0 := by
    simp [f]
    linear_combination 2*(j:ZMod 3)*unit
  have der : ((f.derivative.eval (-j):ℤ):ZMod 3)≠0 := by
    simp [f]
    simpa [mul_assoc,unit,show (3:ZMod 3)=0 by decide] using (show (-(2:ZMod 3))≠0 by decide)
  obtain ⟨s,hs,_⟩ := PairSumFibers.hensel_simple f (-j) ev der
  have hs' : 3*s^3-2*(r:ℤ_[3])*v*s+j=0 := by simpa [f, map_ofNat] using hs
  have hc : 3*(j:ℤ_[3])=r*v*((r:ℤ_[3])+v)-k := by exact_mod_cast h
  refine ⟨3*s,?_,by rw [map_mul, map_ofNat,show (3:ZMod 3)=0 by decide,zero_mul]⟩
  apply sub_eq_zero.mp
  rw [three_scale hc,hs',mul_zero]

theorem three_residual (r v s : ZMod 3) (h : r*v=1) :
    8*r*v-(3*s)^2= -1 := by
  have z : (3:ZMod 3)=0 := by decide
  rw [z,zero_mul,zero_pow (by decide),sub_zero,mul_assoc,h,mul_one]
  decide

theorem even_two_parameters (n : ℤ) (parity : (n:ZMod 2)=0) :
    ∃ v : ℤ_[2], level 1 v 2=n ∧ PadicInt.toZMod v=0 := by
  let f : ℤ[X] := 3*X^2-9*X+C (8-n)
  have ev : ((f.eval 0:ℤ):ZMod 2)=0 := by simp [f,parity]; decide
  have der : ((f.derivative.eval 0:ℤ):ZMod 2)≠0 := by simp [f]; decide
  obtain ⟨v,hv,h0⟩ := PairSumFibers.hensel_simple f 0 ev der
  have eq : 3*v^2-9*v+(8-(n:ℤ_[2]))=0 := by simpa [f, map_ofNat] using hv
  exact ⟨v,by unfold level; linear_combination eq,by simpa using h0⟩

theorem two_squareclasses (a : ZMod 8) :
    3*(4*a-1)=1 ∨ 3*(4*a-1)=5 := by decide +revert +kernel

def good {p : ℕ} (n r v t : ZMod p) :=
  level r v t=n ∧ mirror n r v≠0

private instance {p : ℕ} (n r v t : ZMod p) : Decidable (good n r v t) :=
  inferInstanceAs (Decidable (_ ∧ _))

set_option maxHeartbeats 800000 in
theorem at_seven : ∀ n : ZMod 7, ∃ t : ZMod 7,
    good n 0 0 t ∨ good n 1 1 t ∨ good n 1 (-1) t ∨ good n 1 (-2) t := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem at_thirteen : ∀ n : ZMod 13, ∃ t : ZMod 13,
    good n 0 0 t ∨ good n 1 1 t ∨ good n 1 (-1) t ∨ good n 1 2 t := by decide +kernel

theorem localized_example :
    level (-1:ℤ) 17 6=12 ∧ -27*mirror (12:ℤ) (-1) 17=(-516)*210^2 ∧
    (3:ZMod 5)^3+102*3-828=0 ∧ (3*(3:ZMod 5)^2+102)≠0 ∧
    (1:ℤ)^2+129=2*5*13 ∧ (6:ℤ)^2+129=3*5*11 ∧
    (5:ℤ)^2+129=2*7*11 ∧ (4:ℤ)^2+129*11^2=5^6 := by decide +kernel

theorem norm_twenty_five {a b : ℤ} (h : a^2+129*b^2=25) :
    b=0 ∧ (a=5 ∨ a= -5) := by
  have hb : b=0 := by
    by_contra ne
    have : 1≤b^2 := by
      have hp : 0<b^2 := sq_pos_of_ne_zero ne
      omega
    nlinarith [sq_nonneg a]
  subst b
  simp at h
  exact ⟨rfl,by
    have : (a-5)*(a+5)=0 := by nlinarith [h]
    rcases mul_eq_zero.mp this with h|h <;> omega⟩

end ThreeCubesResearch.MonicLineCubicFields
