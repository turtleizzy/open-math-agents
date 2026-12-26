import Dec26GridCubic
import EisensteinResidual
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.FieldSimp

/-! A noncube over the integers remains a noncube in the Eisenstein field.
The adjugate then detects every zero of the cubic norm. -/

namespace ThreeCubesResearch.NormGrid
open EisensteinResidual QuadraticAlgebra

private theorem no_cube {n : ℤ} (hn : ¬∃ a : ℤ, a^3=n)
    (x y : Eis) (hy : y ≠ 0) (he : x^3=(n:Eis)*y^3) : False := by
  have hn0 : n ≠ 0 := fun h => hn ⟨0,by simp [h]⟩
  have eqn := congrArg QuadraticAlgebra.norm he
  rw [map_pow,map_mul,norm_intCast,Int.cast_id,map_pow] at eqn
  have hy0 : (y.norm:ℚ) ≠ 0 := by exact_mod_cast (EisensteinResidual.norm_pos hy).ne'
  have h0 : (n:ℚ) ≠ 0 := by exact_mod_cast hn0
  have eq' : (x.norm:ℚ)^3=(n:ℚ)^2*(y.norm:ℚ)^3 := by exact_mod_cast eqn
  let t := (x.norm:ℚ)^2 / ((n:ℚ)*(y.norm:ℚ)^2)
  have ht : t^3=(n:ℚ) := by
    unfold t
    field_simp
    linear_combination ((x.norm:ℚ)^3+(n:ℚ)^2*(y.norm:ℚ)^3)*eq'
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (K:=ℚ) (R:=ℤ) (by decide : 0<3)
    (show IsIntegral ℤ (t^3) by rw [ht]; exact isIntegral_algebraMap)
  change (a:ℚ)=t at ha
  rw [← ha] at ht
  exact hn ⟨a,by exact_mod_cast ht⟩

private theorem adj_zero {n : ℤ} (hn : ¬∃ a : ℤ, a^3=n)
    (B : Vec Eis) (h : adj (n:Eis) B = ⟨0,0,0⟩) : B = ⟨0,0,0⟩ := by
  have h0 : B.r^2-(n:Eis)*B.s*B.t = 0 := congrArg Vec.r h
  have h1 : (n:Eis)*B.t^2-B.r*B.s = 0 := congrArg Vec.s h
  have h2 : B.s^2-B.r*B.t = 0 := congrArg Vec.t h
  have ht : B.t = 0 := by
    by_contra ne
    apply no_cube hn B.s B.t ne
    linear_combination B.s*h2 - B.t*h1
  have hs : B.s = 0 := by simpa [ht] using h2
  have hr : B.r = 0 := by simpa [ht] using h0
  exact Vec.ext hr hs ht

theorem nonvanishing {n : ℤ} (hn : ¬∃ a : ℤ, a^3=n)
    {B : Vec Eis} (hb : B.r ≠ 0 ∨ B.s ≠ 0 ∨ B.t ≠ 0) : N (n:Eis) B ≠ 0 := by
  intro hz
  have h := adj_twice (n:Eis) B
  rw [hz, show sc (0:Eis) B = ⟨0,0,0⟩ by simp [sc]] at h
  have eqn := adj_zero hn B (adj_zero hn _ h)
  rw [eqn] at hb
  simp at hb

#print axioms nonvanishing
end ThreeCubesResearch.NormGrid
