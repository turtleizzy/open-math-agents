import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
A determinant Fourier transform over an arbitrary finite commutative ring
with a primitive additive character. The determinant level need not be a unit.
-/

namespace ThreeCubesResearch.FX.DetFourier

open Finset

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
variable {ψ : AddChar R ℂ}

private theorem one (hψ : ψ.IsPrimitive) (a n r : R) :
    (∑ z : R, if z*r=n then ψ (a+z) else 0) =
    ∑ t : R, if t*r=1 then ψ (a+t*n) else 0 := by
  apply mul_left_cancel₀ (show (Fintype.card R:ℂ) ≠ 0 from
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  calc
    _ = ∑ z : R, ∑ t : R, ψ (a+z+t*(n-z*r)) := by
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      simp_rw [AddChar.map_add_eq_mul _ (a+z), ← mul_sum, AddChar.sum_mulShift _ hψ]
      by_cases hz : z*r=n
      · simp [hz,mul_comm]
      · simp [hz,sub_eq_zero,Ne.symm hz]
    _ = ∑ t : R, ∑ z : R, ψ (a+t*n+z*(1-t*r)) := by
      rw [sum_comm]
      refine sum_congr rfl fun t _ => sum_congr rfl fun z _ => ?_
      congr 1
      ring
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      simp_rw [AddChar.map_add_eq_mul _ (a+t*n), ← mul_sum, AddChar.sum_mulShift _ hψ]
      by_cases ht : t*r=1
      · simp [ht,mul_comm]
      · simp [ht,sub_eq_zero,Ne.symm ht]

private theorem two (hψ : ψ.IsPrimitive) (a n b r : R) :
    (∑ y : R, ∑ z : R, if y*b+z*r=n then ψ (a+z) else 0) =
    (Fintype.card R:ℂ) * ∑ t : R, if t*b=0 ∧ t*r=1 then ψ (a+t*n) else 0 := by
  have he (y z : R) : y*b+z*r=n ↔ z*r=n-y*b := by rw [add_comm,eq_sub_iff_add_eq]
  simp_rw [he, one hψ]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases hr : t*r=1
  · have he' (y : R) : a+t*(n-y*b)=(a+t*n)+y*(-(t*b)) := by ring
    simp_rw [if_pos hr,he',AddChar.map_add_eq_mul _ (a+t*n), ← mul_sum,
      AddChar.sum_mulShift _ hψ]
    by_cases hb : t*b=0 <;> simp [hb,hr,mul_comm]
  · simp [hr]

private theorem three (hψ : ψ.IsPrimitive) (a n b c r : R) :
    (∑ x : R, ∑ y : R, ∑ z : R, if x*b+(y*c+z*r)=n then ψ (a+z) else 0) =
    (Fintype.card R:ℂ)^2 * ∑ t : R,
      if t*b=0 ∧ t*c=0 ∧ t*r=1 then ψ (a+t*n) else 0 := by
  have he (x y z : R) : x*b+(y*c+z*r)=n ↔ y*c+z*r=n-x*b := by
    rw [add_comm,eq_sub_iff_add_eq]
  simp_rw [he, two hψ, ← mul_sum]
  rw [sq,mul_assoc]
  congr 1
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases hr : t*c=0 ∧ t*r=1
  · have he' (x : R) : a+t*(n-x*b)=(a+t*n)+x*(-(t*b)) := by ring
    simp_rw [if_pos hr,he',AddChar.map_add_eq_mul _ (a+t*n), ← mul_sum,
      AddChar.sum_mulShift _ hψ]
    by_cases hb : t*b=0 <;> simp [hb,hr,mul_comm]
  · simp [hr]

noncomputable def K2 (ψ : AddChar R ℂ) (m : R) : ℂ :=
  ∑ x : R, ∑ u : R, if u*x=1 then ψ (x+u*m) else 0

noncomputable def K3 (ψ : AddChar R ℂ) (n : R) : ℂ :=
  ∑ m : R, K2 ψ m * ∑ t : R, if t*m=1 then ψ (t*n) else 0

theorem det2 (hψ : ψ.IsPrimitive) (m : R) :
    (∑ x : R, ∑ a : R, ∑ c : R, ∑ y : R, if x*y-a*c=m then ψ (x+y) else 0) =
    (Fintype.card R:ℂ)*K2 ψ m := by
  have he (x a c y : R) : x*y-a*c=c*(-a)+y*x := by ring
  unfold K2
  simp_rw [he,two hψ, ← mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : u*x=1
  · have hj : ∀ a : R, u*a=0 ↔ a=0 := by
      intro a
      constructor
      · intro h
        linear_combination x*h - a*hu
      · rintro rfl
        ring
    simp [hj,hu]
  · simp [hu]

end ThreeCubesResearch.FX.DetFourier

#print axioms ThreeCubesResearch.FX.DetFourier.det2

namespace ThreeCubesResearch.FX.DetFourier

open Finset

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
variable {ψ : AddChar R ℂ}

def det (x a c y b d e f z : R) : R :=
  e*(a*d-b*y)+(f*(b*c-x*d)+z*(x*y-a*c))

private theorem bottom (hψ : ψ.IsPrimitive) (n x a c y b d : R) :
    (∑ e : R, ∑ f : R, ∑ z : R,
        if det x a c y b d e f z=n then ψ (x+y+z) else 0) =
    (Fintype.card R:ℂ)^2 * (if b=0 ∧ d=0 then
      ψ (x+y) * ∑ t : R, if t*(x*y-a*c)=1 then ψ (t*n) else 0 else 0) := by
  unfold det
  rw [three hψ]
  congr 1
  have he (t : R) :
      (t*(a*d-b*y)=0 ∧ t*(b*c-x*d)=0 ∧ t*(x*y-a*c)=1) ↔
      (b=0 ∧ d=0) ∧ t*(x*y-a*c)=1 := by
    constructor
    · rintro ⟨h1,h2,h3⟩
      refine ⟨⟨?_,?_⟩,h3⟩
      · linear_combination -x*h1 - a*h2 - b*h3
      · linear_combination -c*h1 - y*h2 - d*h3
    · rintro ⟨⟨rfl,rfl⟩,h⟩
      exact ⟨by ring,by ring,h⟩
  simp_rw [he]
  by_cases hd : b=0 ∧ d=0
  · rw [if_pos hd,mul_sum]
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : t*(x*y-a*c)=1 <;> simp [hd,ht,AddChar.map_add_eq_mul]
  · simp [hd]

theorem weighted_det2 (hψ : ψ.IsPrimitive) (g : R → ℂ) :
    (∑ x : R, ∑ a : R, ∑ c : R, ∑ y : R, ψ (x+y)*g (x*y-a*c)) =
    (Fintype.card R:ℂ) * ∑ m : R, K2 ψ m * g m := by
  rw [mul_sum]
  simp_rw [← mul_assoc, ← det2 hψ, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp [ite_mul]

theorem det3 (hψ : ψ.IsPrimitive) (n : R) :
    (∑ x : R, ∑ a : R, ∑ c : R, ∑ y : R, ∑ b : R, ∑ d : R,
      ∑ e : R, ∑ f : R, ∑ z : R,
        if det x a c y b d e f z=n then ψ (x+y+z) else 0) =
    (Fintype.card R:ℂ)^3 * K3 ψ n := by
  let g (m : R) : ℂ := ∑ t : R, if t*m=1 then ψ (t*n) else 0
  have he (x a c y : R) : (∑ b : R, ∑ d : R,
      ∑ e : R, ∑ f : R, ∑ z : R,
        if det x a c y b d e f z=n then ψ (x+y+z) else 0) =
      (Fintype.card R:ℂ)^2 * (ψ (x+y) * g (x*y-a*c)) := by
    simp_rw [bottom hψ, ← mul_sum]
    have h (b d : R) (z : ℂ) :
        (if b=0 ∧ d=0 then z else 0) = if b=0 then (if d=0 then z else 0) else 0 := by
      by_cases hb : b=0 <;> simp [hb]
    simp_rw [h,sum_ite_irrel]
    simp [g]
  simp_rw [he, ← mul_sum]
  rw [weighted_det2 hψ g]
  unfold K3
  dsimp [g]
  ring

end ThreeCubesResearch.FX.DetFourier

#print axioms ThreeCubesResearch.FX.DetFourier.weighted_det2
#print axioms ThreeCubesResearch.FX.DetFourier.det3
