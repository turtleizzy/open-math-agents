import TranslatedChordLevels
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Arithmetic of an isolated denominator-five leaf on the surface of level 15. -/
namespace ThreeCubesResearch.TangentLeafFifteen
open TranslatedChordLevels (cubes)

def contact {R : Type*} [CommRing R] (s w : R) : R :=
  -29*s^3+111*s*w^2-5625*s+58*w^3+108750

theorem contact_equation {R : Type*} [CommRing R] (u v w : R)
    (level : u^3+v^3+w^3 = -1875) (polar : 29*(u^2+v^2)-37*w^2 = -1875) :
    contact (u+v) w=0 := by
  unfold contact
  linear_combination 58*level-3*(u+v)*polar

theorem central_contact {R : Type*} [CommRing R] :
    contact (58:R) (-37)=0 := by unfold contact;ring

theorem tangent_factor {R : Type*} [CommRing R] (e z : R) :
    841^3*4*(15*e^3-z^3)-(375*e-1369*z)^3 =
      15*(5*z-37*e)^2*(497155*z+1735411*e) := by ring

theorem plane_factor {R : Type*} [CommRing R] (e x y z : R)
    (level : x^3+y^3+z^3=15*e^3) (plane : 841*(x+y)+1369*z=375*e) :
    3*(375*e-1369*z)*841^2*(x-y)^2=15*(5*z-37*e)^2*(497155*z+1735411*e) := by
  have s : 375*e-1369*z=841*(x+y) := by linear_combination -plane
  rw [← tangent_factor,s]
  linear_combination 4*841^3*level

theorem range_off_node {e z w : ℤ} (he : 0<e) (off : 5*z≠37*e)
    (eq : 3*(375*e-1369*z)*841^2*w^2 = 15*(5*z-37*e)^2*(497155*z+1735411*e)) :
    -4*e ≤ z ∧ z ≤ e := by
  have sqpos : 0<(5*z-37*e)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr off)
  have hge : ¬z< -4*e := by
    intro h
    have l : 0≤3*(375*e-1369*z)*841^2*w^2 := by
      have : 0≤3*(375*e-1369*z)*841^2 := by omega
      exact mul_nonneg this (sq_nonneg _)
    have r : 15*(5*z-37*e)^2*(497155*z+1735411*e)<0 := by
      exact mul_neg_of_pos_of_neg (by omega) (by omega)
    omega
  have hle : ¬e<z := by
    intro h
    have l : 3*(375*e-1369*z)*841^2*w^2 ≤ 0 := by
      have : 3*(375*e-1369*z)*841^2≤0 := by omega
      exact mul_nonpos_of_nonpos_of_nonneg this (sq_nonneg _)
    have r : 0<15*(5*z-37*e)^2*(497155*z+1735411*e) := by
      exact mul_pos (by omega) (by omega)
    omega
  omega

theorem plane_residue (e x y z : ℤ) (plane : 841*(x+y)+1369*z=375*e) :
    841 ∣ z-512*e := by
  use -266*(x+y)-433*z+118*e
  linear_combination 266*plane

def residual (e z : ℤ) : ℤ :=
  let s := (375*e-1369*z)/841
  3*s*(4*(15*e^3-z^3)-s^3)

def candidate (e i : ℤ) := -4*e + (516*e)%841 + 841*i

def passes (e z : ℤ) : Bool :=
  let s := (375*e-1369*z)/841
  if s=0 then z^3==15*e^3
  else let t := residual e z
       let r := Int.sqrt t
       r*r==t

theorem finite_sieve :
    (List.range 1442).all (fun e => (List.range 10).all (fun i =>
      let z := candidate e i
      e==0 || decide ((e:ℤ)<z) || !passes e z || (e==1441 && z == -3970))) = true := by
  decide +kernel

theorem point_passes {e x y z : ℤ} (level : x^3+y^3+z^3=15*e^3)
    (plane : 841*(x+y)+1369*z=375*e) : passes e z=true := by
  have hs : (375*e-1369*z)/841=x+y := by omega
  unfold passes
  rw [hs]
  dsimp only
  split_ifs with h
  · have hx : x= -y := by omega
    subst x
    have hz : z^3=15*e^3 := by linear_combination level
    simp [hz]
  · have hf : 4*(15*e^3-z^3)=(x+y)^3+3*(x+y)*(x-y)^2 := by
      linear_combination -4*level
    have sq : (3*(x+y)*(x-y))*(3*(x+y)*(x-y))=residual e z := by
      unfold residual
      rw [hs,hf]
      ring
    have := (Int.exists_mul_self (residual e z)).mp ⟨_,sq⟩
    simpa using this

theorem denominator_gap {e x y z : ℤ} (he : 0<e) (small : e≤1441)
    (level : x^3+y^3+z^3=15*e^3) (plane : 841*(x+y)+1369*z=375*e) :
    (5*x = -29*e ∧ 5*y = -29*e ∧ 5*z=37*e) ∨ (e=1441 ∧ z= -3970) := by
  have hf := plane_factor e x y z level plane
  by_cases node : 5*z=37*e
  · left
    rw [show 5*z-37*e=0 by omega] at hf
    have neg : 3*(375*e-1369*z)*841^2<0 := by omega
    have same : x=y := by
      by_contra bad
      have pos := sq_pos_of_ne_zero (sub_ne_zero.mpr bad)
      have := mul_neg_of_neg_of_pos neg pos
      simp at hf
      omega
    omega
  · right
    obtain ⟨hzl,hzu⟩ := range_off_node he node hf
    obtain ⟨k,hk⟩ := plane_residue e x y z plane
    let i := (z+4*e)/841
    have hi : 0 ≤ i ∧ i < 10 := by dsimp [i];omega
    have zc : z=candidate e i := by unfold candidate i;omega
    have ee : e.toNat<1442 := by omega
    have ii : i.toNat<10 := by omega
    have f := List.all_eq_true.mp finite_sieve e.toNat (List.mem_range.mpr ee)
    have g := List.all_eq_true.mp f i.toNat (List.mem_range.mpr ii)
    have eqe : (e.toNat:ℤ)=e := Int.toNat_of_nonneg (by omega)
    have eqi : (i.toNat:ℤ)=i := Int.toNat_of_nonneg hi.1
    change (e.toNat==0 || decide ((e.toNat:ℤ)<candidate e.toNat i.toNat) ||
      !passes e.toNat (candidate e.toNat i.toNat) ||
      (e.toNat==1441 && candidate e.toNat i.toNat == -3970))=true at g
    rw [eqe,eqi,← zc] at g
    have en : e.toNat≠0 := by omega
    simp [en,not_lt_of_ge hzu,point_passes level plane] at g
    exact ⟨by omega,g.2⟩

#print axioms point_passes
#print axioms denominator_gap

theorem boundary_discriminant {R : Type*} [CommRing R] (x y z : R)
    (c : x^3+y^3+z^3=0) (l : 841*(x+y)+1369*z=0) :
    3*z*((37*841*(x-y))^2+99431*(25*z)^2)=0 := by
  linear_combination -4*841^3*c+
    ((841*(x+y))^2-841*(x+y)*1369*z+(1369*z)^2+3*841^2*(x-y)^2)*l

theorem q_field_equation (x y z e : ℚ) (level : x^3+y^3+z^3=15*e^3)
    (l₁ : 841*(x+y)+1369*z=375*e) (l₂ : 4*(x+y)+z=15*e) :
    (103*(x-y))^2=26730*e^2 ∨ e=0 := by
  have hz : z=(-247/103)*e := by linarith
  have hs : y=(448/103)*e-x := by linarith
  rw [hz,hs] at level
  rw [hs]
  have eq : ((103*(x-((448/103)*e-x)))^2-26730*e^2)*e=0 := by
    linear_combination (1092727/336)*level
  rcases mul_eq_zero.mp eq with h|h
  · left;linarith
  · exact Or.inr h

#print axioms boundary_discriminant
#print axioms q_field_equation

theorem example_values :
    cubes (2:ℤ) 2 (-1)=15 ∧ cubes (-29:ℤ) (-29) 37=15*5^3 ∧
    cubes (2639:ℤ) 4466 (-3970)=15*1441^3 ∧
    841*(2639+4466)+1369*(-3970:ℤ)=375*1441 ∧ Nat.gcd 2639 1441=1 := by decide +kernel

#print axioms contact_equation
#print axioms central_contact
#print axioms tangent_factor
#print axioms plane_factor
#print axioms range_off_node
#print axioms plane_residue
#print axioms finite_sieve
#print axioms example_values
end ThreeCubesResearch.TangentLeafFifteen
