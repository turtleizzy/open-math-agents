import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-! Affine unit values of binary cubics over prime fields. -/

namespace ThreeCubesResearch.BinaryCubicValues
open Finset Polynomial

private theorem only_multiple {N v : ℕ} (hv : 0<v) (hv' : v<2*N) (h : N∣v) : v=N := by
  obtain ⟨k,rfl⟩ := h
  have hk : k<2 := by
    by_contra! hh
    exact (not_le_of_gt hv') (by simpa [mul_comm] using Nat.mul_le_mul_left N hh)
  interval_cases k <;> simp_all


/-- The power-sum argument used for the fixed pair-sum fibers also produces
a point whose first coordinate is nonzero. This eliminates the points at
infinity when completing the square in a binary cubic with a rational root. -/
theorem mordell_unit {p : ℕ} [Fact p.Prime] (ph : 11≤p) {b : ZMod p} (hb : b≠0) :
    ∃ x y : ZMod p, x≠0 ∧ y^2=x^3+b := by
  have prime : p.Prime := Fact.out
  let m := p/2
  let j := (p-2)/3
  let h := (p-1)-3*j
  have jm : j ≤ m := by dsimp [j,m]; omega
  have pos : 0<h := by dsimp [h,j]; omega
  have hl : h<p-1 := by dsimp [h,j]; omega
  have hj : h+3*j=p-1 := by dsimp [h,j]; omega
  have unique {i : ℕ} (hi : i ≤ m) (hd : p-1∣h+3*i) : i=j := by
    have := only_multiple (by omega : 0<h+3*i) (show h+3*i<2*(p-1) by dsimp [h,j,m] at *; omega) hd
    omega
  have s (k : ℕ) : (∑ x : (ZMod p)ˣ, (x:ZMod p)^k)=if p-1∣k then -1 else 0 := by
    simpa [ZMod.card] using FiniteField.sum_pow_units (ZMod p) k
  by_contra! fail
  have poweq (x : (ZMod p)ˣ) : ((x:ZMod p)^3+b)^m = -1 := by
    have non : ¬IsSquare ((x:ZMod p)^3+b) := by
      rintro ⟨y,hy⟩
      exact fail x y x.ne_zero (by simpa [sq] using hy.symm)
    have hz : (x:ZMod p)^3+b≠0 := fun h => non (h ▸ IsSquare.zero)
    exact (ZMod.pow_div_two_eq_neg_one_or_one p hz).resolve_left
      (fun h => non ((ZMod.euler_criterion p hz).2 h))
  let c (i : ℕ) : ZMod p := b^(m-i)*(m.choose i : ℕ)
  have expand (x : ZMod p) : x^h*(x^3+b)^m = ∑ i ∈ range (m+1), x^(h+3*i)*c i := by
    rw [add_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [c,pow_add,pow_mul]
    ring
  have sum : (∑ x : (ZMod p)ˣ, (x:ZMod p)^h*((x:ZMod p)^3+b)^m)=0 := by
    simp_rw [poweq,mul_neg,mul_one,Finset.sum_neg_distrib,s h,if_neg (Nat.not_dvd_of_pos_of_lt pos hl),neg_zero]
  simp_rw [expand] at sum
  rw [Finset.sum_comm] at sum
  simp_rw [← Finset.sum_mul,s] at sum
  rw [Finset.sum_eq_single j] at sum
  · rw [hj,if_pos (dvd_refl _),neg_one_mul,neg_eq_zero] at sum
    have chooseNe : (m.choose j:ZMod p)≠0 := by
      intro hn
      exact (prime.coprime_iff_not_dvd.1 (prime.coprime_choose_of_lt (by dsimp [m]; omega) jm))
        ((CharP.cast_eq_zero_iff (ZMod p) p _).1 hn)
    exact mul_ne_zero (pow_ne_zero _ hb) chooseNe sum
  · intro i hi hij
    rw [if_neg (fun e => hij (unique (by simpa using hi) e)),zero_mul]
  · simp [Nat.lt_succ_of_le jm]


/-- Completes the square for a separable binary cubic with a linear factor
placed at v=0 by a change of coordinates. -/
theorem linear_factor {p : ℕ} [Fact p.Prime] (hp : 11≤p)
    {a b c r : ZMod p} (ha : a≠0) (hd : b^2-4*a*c≠0) (hr : r≠0) :
    ∃ u v : ZMod p, v*(a*u^2+b*u*v+c*v^2)=r := by
  have h2 : (2:ZMod p)≠0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p)) ((CharP.cast_eq_zero_iff _ p 2).1 h)
  let k := 4*a*r
  have hk : k≠0 := mul_ne_zero (mul_ne_zero (by rw [show (4:ZMod p)=2^2 by ring]; exact pow_ne_zero 2 h2) ha) hr
  obtain ⟨x,y,hx,eq⟩ := mordell_unit hp (b:=k^2*(b^2-4*a*c)) (mul_ne_zero (pow_ne_zero 2 hk) hd)
  let v := k/x
  let u := v*(y/k-b)/(2*a)
  use u,v
  dsimp [u,v]
  field_simp
  dsimp [k] at eq ⊢
  linear_combination (4*a*r)*eq

def form {K : Type*} [CommRing K] (a b c d x y : K) :=
  a*x^3+b*x^2*y+c*x*y^2+d*y^3

def discriminant {K : Type*} [CommRing K] (a b c d : K) :=
  b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d

/-- Every nonsingular binary cubic with a rational projective root
represents every nonzero target over a prime field of order at least 11. -/
theorem of_projective_root {p : ℕ} [Fact p.Prime] (hp : 11≤p)
    {a b c d r : ZMod p} (hd : discriminant a b c d≠0) (hr : r≠0)
    (hf : a=0 ∨ ∃ t, form a b c d t 1=0) :
    ∃ x y : ZMod p, form a b c d x y=r := by
  rcases hf with rfl|⟨t,ht⟩
  · have h : b^2*(c^2-4*b*d)≠0 := by
      convert hd using 1; unfold discriminant; ring
    have hb : b≠0 := by intro bz; apply h; rw [bz]; ring
    obtain ⟨u,v,he⟩ := linear_factor hp hb (right_ne_zero_of_mul h) hr
    exact ⟨u,v,by unfold form; linear_combination he⟩
  · let A := 3*a*t^2+2*b*t+c
    let B := 3*a*t+b
    have hf0 : a*t^3+b*t^2+c*t+d=0 := by simpa [form] using ht
    have disc : A^2*(B^2-4*A*a)≠0 := by
      convert hd using 1
      dsimp [A,B,discriminant]
      linear_combination -(27*a^3*t^3+27*a^2*b*t^2+27*a^2*c*t-27*a^2*d+18*a*b*c-4*b^3)*hf0
    have hA : A≠0 := by intro az; apply disc; rw [az]; ring
    obtain ⟨u,v,he⟩ := linear_factor hp hA (right_ne_zero_of_mul disc) hr
    refine ⟨t*u+v,u,?_⟩
    unfold form
    dsimp [A,B] at he
    linear_combination he+u^3*hf0

#print axioms of_projective_root

/-- A binary cubic with a double and a simple root is equivalent to λX²Y. -/
theorem double_root {K : Type*} [Field K] {a b c d k r : K}
    (hdet : a*d-b*c≠0) (hk : k≠0) :
    ∃ x y : K, k*(a*x+b*y)^2*(c*x+d*y)=r := by
  let det := a*d-b*c
  use (d-b*(r/k))/det,(a*(r/k)-c)/det
  dsimp [det]
  field_simp
  ring

#print axioms double_root
#print axioms mordell_unit
#print axioms linear_factor
end ThreeCubesResearch.BinaryCubicValues
