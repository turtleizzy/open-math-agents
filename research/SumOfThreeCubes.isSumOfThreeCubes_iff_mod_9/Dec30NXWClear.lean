import Mathlib

/-! Uniform denominators for rational cube roots at integer arguments, and a separation bound. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace RigidCube

def Clears (P : ℚ[X]) (n : ℤ) : Prop :=
  ∀ i : ℤ, ∃ j : ℤ, (j:ℚ)=n*P.eval (i:ℚ)

theorem clear_poly (P : ℚ[X]) : ∃ n : ℤ, 0<n ∧ Clears P n := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨n,hn,u⟩ := hp
    obtain ⟨m,hm,v⟩ := hq
    refine ⟨n*m,mul_pos hn hm,?_⟩
    intro i
    obtain ⟨a,r⟩ := u i
    obtain ⟨b,s⟩ := v i
    refine ⟨m*a+n*b,?_⟩
    rw [eval_add]
    push_cast
    rw [r,s]
    ring
  | monomial k a =>
    refine ⟨a.den,by exact_mod_cast a.den_pos,?_⟩
    intro i
    refine ⟨a.num*i^k,?_⟩
    rw [eval_monomial]
    push_cast
    have h : (a.den:ℚ)*a=a.num := by
      have e := Rat.num_div_den a
      have i : (a.den:ℚ)≠0 := by exact_mod_cast a.den_ne_zero
      apply Eq.symm
      rw [mul_comm]
      exact (div_eq_iff i).mp e
    rw [← mul_assoc,h]

theorem clear_root {x : ℚ} {n : ℤ} (h : (n:ℚ)=x^3) : ∃ y : ℤ, (y:ℚ)=x := by
  have q : x.den^3=1 := by rw [← Rat.den_pow,←h];simp
  have e : x.den=1 := by
    by_contra i
    have j : 1<x.den := by have := x.den_pos;omega
    have := one_lt_pow₀ j (by decide : (3:ℕ)≠0)
    omega
  exact ⟨x.num,by conv_rhs => rw [← Rat.num_div_den x,e];simp⟩

theorem Clears.eval_root {P : ℚ[X]} {n i : ℤ} {x : ℚ} (u : Clears P n)
    (h : P.eval (i:ℚ)=x^3) : ∃ y : ℤ, (y:ℚ)=n*x := by
  obtain ⟨a,e⟩ := u i
  apply clear_root (n:=n^2*a)
  push_cast
  rw [e,h]
  ring

theorem separate {x y : ℚ} {N m : ℤ} (p : 0<N) (h : (m:ℚ)=N*(x-y)) :
    |y^2/(x^3-y^3)|≤2*(N:ℚ) := by
  have pn : 0<(N:ℚ) := by exact_mod_cast p
  by_cases t : x^3-y^3=0
  · rw [t,div_zero,abs_zero]
    positivity
  have r : m≠0 := by
    intro q
    rw [q,Int.cast_zero] at h
    have z := sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left pn.ne')
    exact t (by rw [z,sub_self])
  have e : 1≤(N:ℚ)*|x-y| := by
    rw [← abs_of_pos pn,←abs_mul,←h]
    exact_mod_cast Int.one_le_abs r
  have f : 0≤x^2+x*y+y^2 := by nlinarith [sq_nonneg (x+y)]
  rw [abs_div,div_le_iff₀ (abs_pos.mpr t),abs_of_nonneg (sq_nonneg y),
    show x^3-y^3=(x-y)*(x^2+x*y+y^2) by ring,abs_mul,abs_of_nonneg f]
  nlinarith [mul_le_mul_of_nonneg_right e f,sq_nonneg (2*x+y)]

#print axioms clear_poly
#print axioms Clears.eval_root
#print axioms separate
end RigidCube

end ThreeCubesResearch.NX
