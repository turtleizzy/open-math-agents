import Dec28SpinFrame
import Dec26GridQuadratic
import Mathlib.Algebra.CubicDiscriminant

/-! The omitted middle coefficient automatically recovers an integer total. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

open EisensteinResidual QuadraticAlgebra

def traceCube (l : Eis) : ℤ :=
  2*l.re^3+2*l.im^3-3*l.re*l.im*(l.re+l.im)

structure Equations (n d : ℤ) (l : Eis) (B : Vec Eis) : Prop where
  low : (R n B).r = d^2*l.norm
  high : (R n B).t = -2*d^2
  cubic : N (n:Eis) B = (d:Eis)^3*((n:Eis)-l^3)

theorem norm_difference (n : ℤ) (l : Eis) :
    ((n:Eis)-l^3).norm = n^2 - n*traceCube l + l.norm^3 := by
  obtain ⟨a,b⟩ := l
  simp [norm_formula,pow_succ,traceCube]
  ring

theorem Equations.middle {n d : ℤ} {l : Eis} {B : Vec Eis}
    (he : Equations n d l B) (hn : n ≠ 0) :
    (R n B).s^3 + 6*d^4*l.norm*(R n B).s + d^6*(traceCube l-9*n) = 0 := by
  have hm := norm_R n B
  rw [he.cubic,_root_.map_mul,_root_.map_pow,norm_intCast,Int.cast_id,norm_difference,
    N,he.low,he.high] at hm
  apply mul_left_cancel₀ hn
  linear_combination hm

open Polynomial
theorem monic_total (a b : ℤ) (r : ℚ) (h : r^3+a*r+b=0) :
    ∃ s : ℤ, (s:ℚ)=r := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  let f : Cubic ℤ := ⟨1,0,a,b⟩
  refine ⟨f.toPoly,Cubic.monic_of_a_eq_one rfl,?_⟩
  simp only [f,Cubic.toPoly,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,
    algebraMap_int_eq,Int.coe_castRingHom]
  push_cast
  linear_combination h

theorem Equations.total {n d : ℤ} {l : Eis} {B : Vec Eis}
    (he : Equations n d l B) (hn : n ≠ 0) (hd : d ≠ 0) :
    ∃ s : ℤ, (R n B).s = d^2*s ∧ s^3+6*l.norm*s+traceCube l=9*n := by
  have h := he.middle hn
  let u := (R n B).s
  have hq : (u:ℚ)^3+6*(d:ℚ)^4*l.norm*u+(d:ℚ)^6*(traceCube l-9*(n:ℚ))=0 := by
    exact_mod_cast h
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  obtain ⟨s,hs⟩ := monic_total (6*l.norm) (traceCube l-9*n) ((u:ℚ)/d^2) (by
    push_cast
    field_simp
    linear_combination hq)
  have hs' : (R n B).s = d^2*s := by
    have hh := (eq_div_iff (pow_ne_zero 2 hd')).mp hs
    rw [_root_.mul_comm] at hh
    exact_mod_cast hh.symm
  refine ⟨s,hs',?_⟩
  rw [hs'] at h
  apply mul_left_cancel₀ (pow_ne_zero 6 hd)
  linear_combination h

end ThreeCubesResearch.Spin
