import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! Positive rational rank on the actual short Weierstrass curve implies
infinitely many rational companions of the prescribed integer coordinate.
The hypothesis on rank is explicit and is not proved in this file. -/

namespace ThreeCubesResearch.IntegerCoordinate
open WeierstrassCurve

def curve (d : ℚ) : WeierstrassCurve.Affine ℚ :=
  ⟨0,0,0,0,-432*d^2⟩

theorem elliptic {d : ℚ} (hd : d ≠ 0) : (curve d).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  simp [curve, Δ, b₂, b₄, b₆, b₈, hd]

theorem eqn {d X Y : ℚ} :
    (curve d).Equation X Y ↔ Y^2 = X^3 - 432*d^2 := by
  simp [Affine.equation_iff,curve,sub_eq_add_neg]

theorem abscissa {d X Y : ℚ} (hd : d ≠ 0) (h : (curve d).Equation X Y) :
    X ≠ 0 := by
  have hp : 0 < d^2 := sq_pos_of_ne_zero hd
  have h' := eqn.mp h
  rintro rfl
  nlinarith [sq_nonneg Y]

def pair (d X Y : ℚ) : ℚ × ℚ :=
  ((36*d+Y)/(6*X),(36*d-Y)/(6*X))

theorem sum_cubes {d X Y : ℚ} (hd : d ≠ 0) (h : (curve d).Equation X Y) :
    (pair d X Y).1^3 + (pair d X Y).2^3 = d := by
  have hX := abscissa hd h
  change ((36*d+Y)/(6*X))^3 + ((36*d-Y)/(6*X))^3 = d
  field_simp
  linear_combination 216*d*(eqn.mp h)

theorem recover {d X Y : ℚ} (hd : d ≠ 0) (h : (curve d).Equation X Y) :
    (12*d / ((pair d X Y).1 + (pair d X Y).2),
     36*d * ((pair d X Y).1 - (pair d X Y).2) /
        ((pair d X Y).1 + (pair d X Y).2)) = (X,Y) := by
  have hX := abscissa hd h
  have hs : (pair d X Y).1 + (pair d X Y).2 = 12*d/X := by
    simp only [pair]
    field_simp
    ring
  rw [hs]
  apply Prod.ext <;> simp only [pair] <;> field_simp
  ring

def companions (d : ℚ) : Set (ℚ × ℚ) := {p | p.1^3+p.2^3 = d}

def toPair {d : ℚ} (hd : d ≠ 0) : (curve d).Point → Option (companions d)
  | .zero => none
  | .some X Y h => some ⟨pair d X Y,sum_cubes hd h.1⟩

theorem toPair_injective {d : ℚ} (hd : d ≠ 0) : Function.Injective (toPair hd) := by
  rintro (_ | ⟨X,Y,H⟩) (_ | ⟨U,V,K⟩) h
  · rfl
  · cases h
  · cases h
  · have he : pair d X Y = pair d U V := congrArg Subtype.val (Option.some.inj h)
    have he' := recover hd H.1
    rw [he, recover hd K.1] at he'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he'
    rfl

theorem infinite_pairs {d : ℚ} (hd : d ≠ 0) (hr : 0 < Module.finrank ℤ (curve d).Point) :
    (companions d).Infinite := by
  intro hfin
  have : Finite (companions d) := Set.finite_coe_iff.mpr hfin
  have := Finite.of_injective (toPair hd) (toPair_injective hd)
  have ht : Module.IsTorsion ℤ (curve d).Point :=
    isAddTorsion_iff_isTorsion_int.mp isAddTorsion_of_finite
  exact hr.ne' ht.finrank_eq_zero

theorem integer_coordinate (n z : ℤ) (hn : n ≠ z^3)
    (hr : 0 < Module.finrank ℤ (curve (n-z^3 : ℚ)).Point) :
    {p : ℚ × ℚ | p.1^3 + p.2^3 + (z:ℚ)^3 = n}.Infinite := by
  have hd : (n:ℚ) - z^3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  exact Set.Infinite.mono (fun _ h => eq_sub_iff_add_eq.mp h) (infinite_pairs hd hr)

end ThreeCubesResearch.IntegerCoordinate
