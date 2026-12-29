import Dec29FXPencil
import Mathlib.RingTheory.Nilpotent.Basic

/-!
The exact additive elimination used on a simple eigenvalue chart.
The transverse coordinate may range over an arbitrary set of
nilpotents containing zero.
-/

namespace ThreeCubesResearch.FX.Hyperbolic

open Finset ThreeCubesResearch.FX.Witt ThreeCubesResearch.FX.Pencil

variable {R : Type*} [CommRing R]

def level (s e x : R) : R := x^3-s*x^2+e*x
def slope (s e x : R) : R := 3*x^2-2*s*x+e
def lift (s e x z b : R) : R :=
  slope s e x*b+z*((3*x-s)*b^2+z*b^3)

theorem factor (s e x z b : R) :
    level s e (x+z*b) = level s e x + lift s e x z b * z := by
  simp [level,slope,lift]
  ring

theorem lift_injective {s e x z : R} (hx : IsUnit (slope s e x))
    (hz : IsNilpotent z) : Function.Injective (lift s e x z) := by
  intro a b he
  let u := (3*x-s)*(a+b)+z*(a^2+a*b+b^2)
  have hu : IsNilpotent (z*u) := by
    obtain ⟨k,hk⟩ := hz
    exact ⟨k, by rw [mul_pow,hk,zero_mul]⟩
  have ht : IsUnit (slope s e x+z*u) :=
    hu.isUnit_add_left_of_commute hx (Commute.all _ _)
  apply ht.mul_right_inj.mp
  have : (slope s e x+z*u)*a - (slope s e x+z*u)*b =
      lift s e x z a - lift s e x z b := by
    dsimp [u,lift]
    ring
  exact sub_eq_zero.mp (this.trans (sub_eq_zero.mpr he))

variable [Fintype R] [DecidableEq R] {ψ : AddChar R ℂ}

theorem chart {s e x : R} (hψ : ψ.IsPrimitive) (hx : IsUnit (slope s e x))
    (T : Finset R) (h0 : 0 ∈ T) (hT : ∀ z ∈ T, IsNilpotent z) :
    (∑ z ∈ T, ∑ b : R, ψ (level s e (x+z*b))) =
      (Fintype.card R : ℂ) * ψ (level s e x) := by
  have h (z : R) (hz : z ∈ T) :
      (∑ b : R, ψ (level s e (x+z*b))) =
        if z=0 then (Fintype.card R : ℂ) * ψ (level s e x) else 0 := by
    let σ : R ≃ R := Equiv.ofBijective (lift s e x z)
      (Finite.injective_iff_bijective.mp (lift_injective hx (hT z hz)))
    simp_rw [factor,AddChar.map_add_eq_mul,← mul_sum]
    have hs : (∑ b : R, ψ (lift s e x z b * z)) = ∑ b : R, ψ (b*z) :=
      Fintype.sum_equiv σ _ _ fun _ => rfl
    rw [hs,AddChar.sum_mulShift _ hψ]
    split <;> simp [mul_comm]
  rw [sum_congr rfl h]
  simp [h0]

#print axioms factor
#print axioms lift_injective
#print axioms chart

end ThreeCubesResearch.FX.Hyperbolic
