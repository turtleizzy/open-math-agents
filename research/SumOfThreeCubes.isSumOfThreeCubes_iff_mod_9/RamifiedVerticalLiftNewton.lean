module

public import RamifiedVerticalLiftData
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

namespace ThreeCubesResearch.RamifiedVerticalLift
open Polynomial

private def tailE {R : Type*} [CommRing R] (b : R) : R :=
  5*b^2+20*b^3+45*b^4+54*b^5+27*b^6

private theorem ternary_slope (x h : ℤ) : ∃ k : ℤ, ternary (x+h)-ternary x=h*(2+3*k) := by
  have Hd := Polynomial.sub_dvd_eval_sub (x+h) x (tailE (X : ℤ[X]))
  simp only [tailE,eval_add,eval_mul,eval_pow,eval_ofNat,eval_X,add_sub_cancel_left] at Hd
  obtain ⟨k,hk⟩ := Hd
  refine ⟨k,?_⟩
  unfold ternary
  linear_combination 3*hk

private theorem factor_slope (s a d j n v w : ℤ) : v-w∣factor s a d j v n-factor s a d j w n := by
  have Hd := Polynomial.sub_dvd_eval_sub v w
    (factor (C s) (C a) (C d) (C j) X (C n))
  simpa only [factor,fifth,eval_add,eval_sub,eval_mul,eval_pow,eval_ofNat,eval_X,eval_C] using Hd

@[expose] public def function (s a d j g b : ℤ) : ℤ :=
  ternary b*factor s a d j (level g (1+3*b)) (level g 1)
@[expose] public def slope (s a d j g : ℤ) : ℤ :=
  2*factor s a d j (level g 1) (level g 1)

public theorem function_slope (s a d j g x h : ℤ) :
    ∃ z : ℤ, function s a d j g (x+h)-function s a d j g x = h*(slope s a d j g+3*z) := by
  let n := level g 1
  let m := level g (1+3*x)
  let M := level g (1+3*(x+h))
  let C := factor s a d j n n
  let B := factor s a d j m n
  let A := factor s a d j M n
  have hM : M-n=9*g*ternary (x+h) := level_difference _ _
  have hm : m-n=9*g*ternary x := level_difference _ _
  obtain ⟨p,hp⟩ := factor_slope s a d j n m n
  obtain ⟨q,hq⟩ := factor_slope s a d j n M m
  change B-C=(m-n)*p at hp
  change A-B=(M-m)*q at hq
  obtain ⟨k,hk⟩ := ternary_slope x h
  have hAB : A-B=9*g*(ternary (x+h)-ternary x)*q := by
    linear_combination hq+q*(hM-hm)
  have hBC : B=C+9*g*ternary x*p := by rw [hm] at hp;omega
  refine ⟨k*C+3*g*(2+3*k)*(ternary x*p+ternary (x+h)*q),?_⟩
  change ternary (x+h)*A-ternary x*B=h*(2*C+_)
  calc
    _ = (ternary (x+h)-ternary x)*B+ternary (x+h)*(A-B) := by ring
    _ = _ := by rw [hAB,hBC,hk];ring

public theorem lift {f : ℤ → ℤ} {v : ℤ} (hv : ¬3∣v)
    (hf : ∀ x h : ℤ, ∃ z : ℤ, f (x+h)-f x=h*(v+3*z))
    (y : ℤ) (k : ℕ) : ∃ x : ℤ, (3:ℤ)^k∣y-f x := by
  have v2 : 3∣1-v^2 := by
    have vu : (v:ZMod 3) ≠ 0 := fun h => hv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h)
    have hh := (show ∀ a : ZMod 3, a≠0 → 1-a^2=0 by decide +kernel) _ vu
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1
    push_cast
    exact hh
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨x,i,hi⟩ := ih
    obtain ⟨j,hj⟩ := v2
    obtain ⟨z,hz⟩ := hf x (v*(y-f x))
    refine ⟨x+v*(y-f x),i*(j-v*z),?_⟩
    rw [pow_succ]
    calc
      _ = (y-f x)*(1-v^2-3*v*z) := by linear_combination -hz
      _ = _ := by rw [hi,hj];ring

public theorem slope_unit (s a d : ℤ) (hs : s=1 ∨ s= -1) (ha : ¬3∣a) (hd : ¬3∣d) :
    ¬3∣slope s a d (seed a d) (gain a d (seed a d)) := by
  let f (s a d : ZMod 3) := 2*factor s a d (seed a d) (level (gain a d (seed a d)) 1)
    (level (gain a d (seed a d)) 1)
  have H : ∀ s a d : ZMod 3, s≠0 → a≠0 → d≠0 → f s a d ≠ 0 := by decide +kernel
  have A : (a:ZMod 3)≠0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h)
  have D : (d:ZMod 3)≠0 := fun h => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h)
  have S : (s:ZMod 3)≠0 := by rcases hs with rfl|rfl <;> decide
  intro bad
  apply H s a d S A D
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 bad
  simpa only [slope,f,factor,fifth,seed,gain,level,Int.cast_sub,Int.cast_add,Int.cast_mul,
    Int.cast_pow,Int.cast_ofNat,Int.cast_one] using z

#print axioms lift
end ThreeCubesResearch.RamifiedVerticalLift
