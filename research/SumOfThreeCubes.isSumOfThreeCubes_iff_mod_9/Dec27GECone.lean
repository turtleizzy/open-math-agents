import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The additive Fourier transform of the nonsplit four-dimensional cone
in the eigenline model. See Dec27GECone.md. -/

namespace ThreeCubesResearch.Dec27GE.Cone

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {ψ : AddChar F ℂ}

private theorem sum_square (h2 : ringChar F ≠ 2) (f : F → ℂ) :
    ∑ x : F, f (x^2) = ∑ t : F, ((quadraticChar F t : ℂ) + 1) * f t := by
  calc
    _ = ∑ x : F, ∑ t : F, if x^2=t then f t else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h := congrArg (fun n : ℤ => (n:ℂ)) (quadraticChar_card_sqrts h2 t)
      simp only [Set.toFinset_ofPred, Int.cast_natCast, Int.cast_add, Int.cast_one] at h
      rw [h]

theorem twist (h2 : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    {d : F} (hd : ¬ IsSquare d) {t : F} (ht : t ≠ 0) :
    (∑ x : F, ψ (d*t*x^2)) = - ∑ x : F, ψ (t*x^2) := by
  have dn : d ≠ 0 := fun e => hd (e ▸ IsSquare.zero)
  have c : quadraticChar F d = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hd
  have e : (∑ x : F, ψ (t*x^2)) =
      ∑ u : F, (((quadraticChar F (d*u) : ℂ)+1)*ψ (t*(d*u))) := by
    rw [sum_square h2 (fun x => ψ (t*x))]
    exact (Fintype.sum_bijective _ (mulLeft_bijective₀ d dn) _ _ fun u => rfl).symm
  rw [e, sum_square h2 (fun x => ψ (d*t*x)), eq_neg_iff_add_eq_zero, ← sum_add_distrib]
  calc
    _ = 2 * ∑ u : F, ψ (u * (d*t)) := by
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [map_mul (quadraticChar F) d u, c, Int.cast_mul, Int.cast_neg, Int.cast_one,
        show t*(d*u) = u*(d*t) by ring, mul_comm (d*t)]
      ring
    _ = 0 := by rw [AddChar.sum_mulShift _ hψ, if_neg (mul_ne_zero dn ht), Nat.cast_zero, mul_zero]

theorem product (h2 : (2:F) ≠ 0) (hψ : ψ.IsPrimitive)
    {t : F} (ht : t ≠ 0) :
    (∑ x : F, ψ (t*x^2)) * (∑ x : F, ψ (-t*x^2)) = Fintype.card F := by
  calc
    _ = ∑ x : F, ∑ y : F, ψ (t*(x+y)^2 + -t*x^2) := by
      rw [mul_comm, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine (Fintype.sum_bijective _ (AddGroup.addLeft_bijective x) _ _ ?_).symm
      intro y
      rw [AddChar.map_add_eq_mul, mul_comm]
    _ = ∑ y : F, ψ (t*y^2) * (∑ x : F, ψ (x*(2*t*y))) := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [show t*(x+y)^2 + -t*x^2 = t*y^2 + x*(2*t*y) by ring,
        AddChar.map_add_eq_mul]
    _ = _ := by
      simp [AddChar.sum_mulShift _ hψ, mul_eq_zero, h2, ht]

theorem norm_sum (h2 : (2:F) ≠ 0) (hc : ringChar F ≠ 2)
    (hd : ¬ IsSquare (-(3:F))) (hψ : ψ.IsPrimitive)
    {t : F} (ht : t ≠ 0) :
    (∑ x : F, ψ (t*x^2)) * (∑ x : F, ψ (3*t*x^2)) = -(Fintype.card F:ℂ) := by
  rw [show 3*t = -3 * -t by ring, twist hc hψ hd (neg_ne_zero.mpr ht), mul_neg,
      product h2 hψ ht]

end ThreeCubesResearch.Dec27GE.Cone

#print axioms ThreeCubesResearch.Dec27GE.Cone.norm_sum

namespace ThreeCubesResearch.Dec27GE.Cone

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {ψ : AddChar F ℂ}

private theorem pair_sum (hψ : ψ.IsPrimitive) {r : F} (hr : r ≠ 0) (v w : F) :
    (∑ y : F, ∑ z : F, ψ (r*(y*z)+y*w+z*v)) =
    (Fintype.card F : ℂ)*ψ (-v*w/r) := by
  have h : ∀ y : F, r*y+v=0 ↔ y=-v/r := fun y => by
    rw [eq_div_iff hr, mul_comm y r, eq_neg_iff_add_eq_zero]
  have e : ∀ y z : F, r*(y*z)+y*w+z*v=y*w+z*(r*y+v) := fun y z => by ring
  simp_rw [e, AddChar.map_add_eq_mul, ← mul_sum, AddChar.sum_mulShift _ hψ, h]
  simp [div_mul_eq_mul_div, mul_comm (Fintype.card F : ℂ)]

omit [DecidableEq F] in
private theorem shift_sq {r : F} (hr : r ≠ 0) (t b : F) :
    (∑ x : F, ψ (t*r*x^2+2*t*b*x)) =
    ψ (-(t*b^2)/r) * ∑ x : F, ψ (t*r*x^2) := by
  rw [mul_sum]
  refine Fintype.sum_bijective _ (AddGroup.addRight_bijective (b/r)) _ _ ?_
  intro x
  rw [← AddChar.map_add_eq_mul]
  congr 1
  field_simp
  ring

def Q (x a y z : F) := x^2+3*a^2+y*z
def T (x a y z u b v w : F) := 2*u*x + 2*3*b*a + y*w + z*v

noncomputable def kernel (ψ : AddChar F ℂ) (r u b v w : F) : ℂ :=
  ∑ x : F, ∑ a : F, ∑ y : F, ∑ z : F, ψ (r*Q x a y z+T x a y z u b v w)

theorem kernel_ne (h2 : (2:F) ≠ 0) (hc : ringChar F ≠ 2)
    (hd : ¬ IsSquare (-(3:F))) (hψ : ψ.IsPrimitive)
    {r : F} (hr : r ≠ 0) (u b v w : F) :
    kernel ψ r u b v w = -(Fintype.card F:ℂ)^2 * ψ (-Q u b v w/r) := by
  have e : ∀ x a y z : F, r*Q x a y z + T x a y z u b v w =
      (1*r*x^2+2*1*u*x) + (3*r*a^2+2*3*b*a) + (r*(y*z)+y*w+z*v) :=
    fun x a y z => by unfold Q T; ring
  unfold kernel
  simp_rw [e, AddChar.map_add_eq_mul _ (_+_) (r*(_*_)+_*w+_*v), ← mul_sum,
    pair_sum hψ hr, ← sum_mul, AddChar.map_add_eq_mul _ (_+_) (_+_), ← mul_sum, ← sum_mul,
    shift_sq hr 1, shift_sq hr 3, one_mul]
  have s := norm_sum h2 hc hd hψ hr
  calc
    _ = (Fintype.card F:ℂ) *
        ((∑ x : F, ψ (r*x^2)) * ∑ x : F, ψ (3*r*x^2)) *
        (ψ (-(u^2)/r) * ψ (-(3*b^2)/r) * ψ (-v*w/r)) := by ring
    _ = _ := by
      rw [s, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
         show -(u^2)/r + -(3*b^2)/r + -v*w/r = -Q u b v w/r by unfold Q; ring]
      ring

end ThreeCubesResearch.Dec27GE.Cone
#print axioms ThreeCubesResearch.Dec27GE.Cone.kernel_ne

namespace ThreeCubesResearch.Dec27GE.Cone

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {ψ : AddChar F ℂ}

def zeroTerm (x a y z : F) : ℂ :=
  if x=0 ∧ a=0 ∧ y=0 ∧ z=0 then 1 else 0

theorem kernel_zero (h2 : (2:F) ≠ 0)
    (hd : ¬ IsSquare (-(3:F))) (hψ : ψ.IsPrimitive) (u b v w : F) :
    kernel ψ 0 u b v w = (Fintype.card F:ℂ)^4 * zeroTerm u b v w := by
  have h3 : (3:F) ≠ 0 := by
    intro h
    exact hd (by rw [h, neg_zero]; exact IsSquare.zero)
  have e : ∀ x a y z : F, 0*Q x a y z + T x a y z u b v w =
      x*(2*u) + (a*(2*3*b) + (y*w+z*v)) := fun x a y z => by unfold T; ring
  unfold kernel
  simp_rw [e, AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul, AddChar.sum_mulShift _ hψ]
  simp only [mul_eq_zero, h2, h3, false_or, zeroTerm]
  by_cases hu : u=0 <;> by_cases hb : b=0 <;> by_cases hv : v=0 <;> by_cases hw : w=0 <;>
    simp [hu,hb,hv,hw]
  ring

noncomputable def surface (ψ : AddChar F ℂ) (u b v w : F) : ℂ :=
  ∑ x : F, ∑ a : F, ∑ y : F, ∑ z : F, if Q x a y z = 0 then ψ (T x a y z u b v w) else 0

theorem kernelSum (hψ : ψ.IsPrimitive) (u b v w : F) :
    ∑ r : F, kernel ψ r u b v w = (Fintype.card F:ℂ) * surface ψ u b v w := by
  unfold kernel surface
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp_rw [AddChar.map_add_eq_mul, ← sum_mul, AddChar.sum_mulShift _ hψ]
  by_cases h : Q x a y z=0 <;> simp [h]

theorem surface_eq (h2 : (2:F) ≠ 0) (hc : ringChar F ≠ 2)
    (hd : ¬ IsSquare (-(3:F))) (hψ : ψ.IsPrimitive) (u b v w : F) :
    surface ψ u b v w = (Fintype.card F:ℂ) -
      (Fintype.card F:ℂ)^2 * (if Q u b v w=0 then 1 else 0) +
      (Fintype.card F:ℂ)^3 * zeroTerm u b v w := by
  have hq : (Fintype.card F:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ke : ∀ r : F, kernel ψ r u b v w =
      -(Fintype.card F:ℂ)^2 * ψ (r⁻¹ * (-Q u b v w)) +
      if r=0 then (Fintype.card F:ℂ)^2 + (Fintype.card F:ℂ)^4 * zeroTerm u b v w else 0 := by
    intro r
    by_cases hr : r=0
    · rw [hr, kernel_zero h2 hd hψ]
      simp
    · rw [kernel_ne h2 hc hd hψ hr, if_neg hr, add_zero, div_eq_mul_inv, mul_comm _ r⁻¹]
  have invsum : (∑ r : F, ψ (r⁻¹ * (-Q u b v w))) = ∑ r : F, ψ (r*(-Q u b v w)) :=
    Fintype.sum_bijective _ (Equiv.inv F).bijective _ _ fun r => rfl
  apply mul_left_cancel₀ hq
  rw [← kernelSum hψ]
  simp_rw [ke, sum_add_distrib, ← mul_sum, Fintype.sum_ite_eq', invsum,
    AddChar.sum_mulShift _ hψ]
  by_cases h : Q u b v w=0 <;> simp [h] <;> ring

end ThreeCubesResearch.Dec27GE.Cone

#print axioms ThreeCubesResearch.Dec27GE.Cone.surface_eq

namespace ThreeCubesResearch.Dec27GE.Cone

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {ψ : AddChar F ℂ}

noncomputable def eig (x a y z : F) : ℂ :=
  (if Q x a y z = 0 then 1 else 0) - (Fintype.card F:ℂ) * zeroTerm x a y z

theorem eigen_identity (h2 : (2:F) ≠ 0) (hc : ringChar F ≠ 2)
    (hd : ¬ IsSquare (-(3:F))) (hψ : ψ.IsPrimitive) (u b v w : F) :
    (∑ x : F, ∑ a : F, ∑ y : F, ∑ z : F,
      eig x a y z * ψ (T x a y z u b v w)) = -(Fintype.card F:ℂ)^2 * eig u b v w := by
  have d : (∑ x : F, ∑ a : F, ∑ y : F, ∑ z : F,
      (Fintype.card F:ℂ) * zeroTerm x a y z * ψ (T x a y z u b v w)) = Fintype.card F := by
    simp [zeroTerm, ite_mul, mul_ite, ite_and, T]
  calc
    _ = surface ψ u b v w - (Fintype.card F:ℂ) := by
      unfold eig
      simp_rw [sub_mul, sum_sub_distrib]
      rw [d]
      simp [ite_mul, surface]
    _ = _ := by
      rw [surface_eq h2 hc hd hψ]
      unfold eig
      ring

end ThreeCubesResearch.Dec27GE.Cone

#print axioms ThreeCubesResearch.Dec27GE.Cone.eigen_identity
