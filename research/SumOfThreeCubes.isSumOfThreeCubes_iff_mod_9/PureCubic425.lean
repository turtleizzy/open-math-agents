import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Norm 114 in the cubic order with θ³=425 and η=θ²/5. Multiplication by
a positive unit and its inverse preserves the third coefficient modulo two. -/

namespace ThreeCubesResearch.PureCubic425

structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

def norm (v : Row) := v.a^3+425*v.b^3+1445*v.c^3-255*v.a*v.b*v.c

def mul (v w : Row) : Row :=
  ⟨v.a*w.a+85*(v.b*w.c+v.c*w.b),v.a*w.b+v.b*w.a+17*v.c*w.c,
    v.a*w.c+v.c*w.a+5*v.b*w.b⟩

def up : Row := ⟨165241,21978,14616⟩
def down : Row := ⟨1,54,-36⟩

theorem units : mul up down=⟨1,0,0⟩ ∧ norm up=1 ∧ norm down=1 := by decide +kernel

theorem mul_norm (v w : Row) : norm (mul v w)=norm v*norm w := by unfold norm mul;ring

def realVal (θ η : ℝ) (v : Row) : ℝ := v.a+v.b*θ+v.c*η

theorem mul_val {θ η : ℝ} (h1 : θ^2=5*η) (h2 : θ*η=85) (h3 : η^2=17*θ)
    (v w : Row) : realVal θ η (mul v w)=realVal θ η v*realVal θ η w := by
  unfold realVal mul
  push_cast
  linear_combination -(v.b:ℝ)*w.b*h1 - ((v.b:ℝ)*w.c+(v.c:ℝ)*w.b)*h2 - (v.c:ℝ)*w.c*h3

def iterate (unit : Row) : ℕ → Row → Row
  | 0,v => v
  | n+1,v => mul unit (iterate unit n v)

private theorem iter_data {θ η : ℝ} (h1 : θ^2=5*η) (h2 : θ*η=85) (h3 : η^2=17*θ)
    {d : Row} (du : norm d=1) (even : ∀ v, (mul d v).c%2=v.c%2)
    (v : Row) (n : ℕ) : norm (iterate d n v)=norm v ∧ (iterate d n v).c%2=v.c%2 ∧
      realVal θ η (iterate d n v)=(realVal θ η d)^n*realVal θ η v := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    simp only [iterate,mul_norm,du,one_mul,even,mul_val h1 h2 h3,ih.1,ih.2.1,ih.2.2,pow_succ]
    constructor <;> first | trivial | constructor <;> first | trivial | ring

theorem scale {θ η : ℝ} (h1 : θ^2=5*η) (h2 : θ*η=85) (h3 : η^2=17*θ)
    (v : Row) (k : ℤ) : ∃ w : Row, norm w=norm v ∧ w.c%2=v.c%2 ∧
      realVal θ η w=(realVal θ η up)^k*realVal θ η v := by
  have P : realVal θ η up*realVal θ η down=1 := by
    rw [←mul_val h1 h2 h3,units.1]; simp [realVal]
  have ne := left_ne_zero_of_mul_eq_one P
  have inv : realVal θ η down=(realVal θ η up)⁻¹ := by field_simp; linarith
  cases k with
  | ofNat n =>
    refine ⟨iterate up n v,?_⟩
    simpa using iter_data h1 h2 h3 (d:=up) units.2.1 (by intro w;dsimp [up,mul];omega) v n
  | negSucc n =>
    refine ⟨iterate down (n+1) v,?_⟩
    have H := iter_data h1 h2 h3 (d:=down) units.2.2 (by intro w;dsimp [down,mul];omega) v (n+1)
    simpa [inv,zpow_negSucc,inv_pow] using H

private def xs : List ℤ := [-351,-266,-181,-96,-11,74,159,244,329]
private def ys : List ℤ := (List.range 121).map (fun (j:ℕ)=>(j:ℤ)-60)
private def zs : List ℤ := (List.range 81).map (fun (j:ℕ)=>(j:ℤ)-40)

private theorem xcheck : (List.range 801).all (fun i =>
    let a := (i:ℤ)-400
    decide (a^3%85≠114%85) || xs.contains a)=true := by decide +kernel

private theorem boxcheck : xs.all (fun a => ys.all (fun b => zs.all (fun c =>
    decide (c%2≠0 ∨ norm ⟨a,b,c⟩≠114))))=true := by decide +kernel

theorem box (v : Row) (a : -400≤v.a ∧ v.a≤400) (b : -60≤v.b ∧ v.b≤60)
    (c : -40≤v.c ∧ v.c≤40) (parity : v.c%2=0) : norm v≠114 := by
  intro n
  have h : v.a^3≡114 [ZMOD 85] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨5*v.b^3+17*v.c^3-3*v.a*v.b*v.c,by unfold norm at n; linear_combination -n⟩
  have A := List.all_eq_true.mp xcheck (v.a+400).toNat (List.mem_range.mpr (by omega))
  have ea : ((v.a+400).toNat:ℤ)-400=v.a := by omega
  change (decide ((((v.a+400).toNat:ℤ)-400)^3%85≠114%85) || xs.contains (((v.a+400).toNat:ℤ)-400))=true at A
  rw [ea] at A
  have AH : v.a∈xs := by simpa [show v.a^3%85=114%85 from h] using A
  have bi : (v.b+60).toNat<121 := by omega
  have B : v.b∈ys := by unfold ys; exact List.mem_map.mpr ⟨(v.b+60).toNat,List.mem_range.mpr bi,by omega⟩
  have ci : (v.c+40).toNat<81 := by omega
  have C : v.c∈zs := by unfold zs; exact List.mem_map.mpr ⟨(v.c+40).toNat,List.mem_range.mpr ci,by omega⟩
  have bad := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp boxcheck v.a AH) v.b B) v.c C)
  exact (bad.resolve_left (not_not.mpr parity)) n

end ThreeCubesResearch.PureCubic425
