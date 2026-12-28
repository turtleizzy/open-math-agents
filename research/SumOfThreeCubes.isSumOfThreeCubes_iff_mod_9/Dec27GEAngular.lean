import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-! The local counts and the identities in the lifted angular estimate. -/
namespace ThreeCubesResearch.Dec27GE.Angular

open Finset

section Counts

theorem uniform_mean {R : Type*} [Fintype R] [DecidableEq R] (g : R → R) :
    (∑ t : R, ∑ x : R, if g x = t then (1 : ℕ) else 0) = Fintype.card R := by
  rw [sum_comm]
  simp

variable {R : Type*} [Field R] [Fintype R] [DecidableEq R]

theorem complete_mean (h₂ : (2 : R) ≠ 0) (n : R) :
    (∑ d : R, ∑ y : R, ∑ z : R,
      if d ≠ 0 ∧ 3*d*(2*y-d)^2 = 4*(n-z^3)-d^3 then (1:ℕ) else 0) +
    Fintype.card R * (∑ z : R, if z^3 = n then (1:ℕ) else 0) =
    ∑ x : R, ∑ y : R, ∑ z : R, if x^3+y^3+z^3 = n then (1:ℕ) else 0 := by
  have h4 : (4 : R) ≠ 0 := by
    rw [show (4 : R) = 2 * 2 by norm_num]
    exact mul_ne_zero h₂ h₂
  have hz : Fintype.card R * (∑ z : R, if z^3 = n then (1:ℕ) else 0) =
      ∑ d : R, ∑ _ : R, ∑ z : R, if d = 0 ∧ z^3 = n then (1:ℕ) else 0 := by
    simp [ite_and]
  rw [hz, ← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => Fintype.sum_equiv (Equiv.subRight y) _ _ fun d => ?_
  refine sum_congr rfl fun z _ => ?_
  change _ = if (d-y)^3+y^3+z^3 = n then (1 : ℕ) else 0
  by_cases hd : d = 0
  · have hh : (d-y)^3+y^3+z^3 = z^3 := by rw [hd]; ring
    rw [hh]
    simp [hd]
  have he : 3*d*(2*y-d)^2 = 4*(n-z^3)-d^3 ↔ (d-y)^3+y^3+z^3 = n := by
    constructor
    · intro h
      apply mul_left_cancel₀ h4
      linear_combination h
    · intro h
      linear_combination 4*h
  simp [hd, he]

theorem local_partition (h₂ : (2 : R) ≠ 0) (n : R) :
    (∑ d : R, ∑ w : R, ∑ z : R,
      if d ≠ 0 ∧ 3*d*w^2 = 4*(n-z^3)-d^3 then (1:ℕ) else 0) +
    Fintype.card R * (∑ z : R, if z^3 = n then (1:ℕ) else 0) =
    ∑ x : R, ∑ y : R, ∑ z : R, if x^3+y^3+z^3 = n then (1:ℕ) else 0 := by
  rw [← complete_mean h₂]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  exact (Fintype.sum_equiv ((Equiv.mulLeft₀ (2 : R) h₂).trans (Equiv.subRight d))
    _ _ fun _ => rfl).symm

end Counts

section Representatives

variable {u v t n z : ℤ}

def A (n u v t : ℤ) := t^3-3*n*u*v*t-n*u^3-n^2*v^3
def Q (n u v : ℤ) := u^3-n*v^3
def W (n u v t : ℤ) := -v*t^2+u^2*t+2*n*u*v^2
def J (u v t : ℤ) := v*t+u^2
def Z (n u v t : ℤ) := u*t+n*v^2

theorem representative_identity (n u v t : ℤ) :
    J u v t*W n u v t + v^2*A n u v t = Q n u v*Z n u v t := by
  unfold J W A Q Z
  ring

theorem short_root {m : ℤ} (hz : z^3 ≡ n [ZMOD m]) (ht : t ≡ u*z+v*z^2 [ZMOD m]) :
    A n u v t ≡ 0 [ZMOD m] ∧ Q n u v*z ≡ W n u v t [ZMOD m] ∧
    z*J u v t ≡ Z n u v t [ZMOD m] := by
  unfold A Q W J Z
  have hn := hz.symm
  have hu := Int.ModEq.refl (n := m) u
  have hv := Int.ModEq.refl (n := m) v
  have hx := Int.ModEq.refl (n := m) z
  have h₂ := Int.ModEq.refl (n := m) (2 : ℤ)
  have h₃ := Int.ModEq.refl (n := m) (3 : ℤ)
  have ha := (((ht.pow 3).sub ((((h₃.mul hn).mul hu).mul hv).mul ht)).sub
        (hn.mul (hu.pow 3))).sub ((hn.pow 2).mul (hv.pow 3))
  have hq := ((hu.pow 3).sub (hn.mul (hv.pow 3))).mul hx
  have hw := (((hv.neg).mul (ht.pow 2)).add ((hu.pow 2).mul ht)).add
        (((h₂.mul hn).mul hu).mul (hv.pow 2))
  have hj := hx.mul ((hv.mul ht).add (hu.pow 2))
  have hZ := (hu.mul ht).add (hn.mul (hv.pow 2))
  refine ⟨ha.trans ?_, hq.trans (Int.ModEq.trans ?_ hw.symm),
        hj.trans (Int.ModEq.trans ?_ hZ.symm)⟩ <;> ring_nf <;> exact Int.ModEq.refl _

/-- Dividing by a moving cubic modulus before reducing to the reciprocal
phase. The proof does not require the residual modulus q to be coprime to m. -/
theorem lifted_pole {m l e g q j k r : ℤ} (hm : m ≠ 0) (hl : l ≠ 0)
    (ha : A n u (l*v) t = g*m) (hj : J u (l*v) t = l*j)
    (hq : Q n u (l*v) = l^3*q)
    (hk : l*m*k = e*(Q n u (l*v)*z-W n u (l*v) t))
    (hr : z*J u (l*v) t-Z n u (l*v) t = m*r) :
    j*k-e*v^2*g = e*l*q*r := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hl) hm)
  calc
    l^2*m*(j*k-e*v^2*g) =
        J u (l*v) t*(l*m*k)-e*(l*v)^2*A n u (l*v) t := by
            rw [hj,ha]
            ring
    _ = e*Q n u (l*v)*(z*J u (l*v) t-Z n u (l*v) t) := by
            rw [hk]
            linear_combination -e * representative_identity n u (l*v) t
    _ = l^2*m*(e*l*q*r) := by rw [hr,hq]; ring

end Representatives

#print axioms uniform_mean
#print axioms complete_mean
#print axioms local_partition
#print axioms representative_identity
#print axioms short_root
#print axioms lifted_pole

end ThreeCubesResearch.Dec27GE.Angular
