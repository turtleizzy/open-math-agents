import Dec29SevenResonance
import Dec29SevenProgression

/-! A lower bound at a small multiple of a modulus with a short gradient vector. -/
namespace ThreeCubesResearch.Seven

open Stride DyadicCount FX.Mesh

def anchored (D : ℤ) (A : Vec) (T : ℕ → Vec) (r : ℕ) : Prop :=
  ∀ i, (r:ℤ)∣D*T r i-A i

variable {q r k a d : ℕ} {T : ℕ → Vec} {n D R : ℤ} {A v : Vec}

theorem drop (row : Row n T) (hq : 0< q) (hr : 0< r)
    (u : parallel q v (T q)) (l : anchored D A T r)
    (x : sz (T q) ≤ R) (y : sz (T (q*r)) ≤ R) (s : 18*sz v*R < (q:ℤ)^2) :
    (r:ℤ)∣dot v (D • T q-A) := by
  have e := freeze row hq hr u x y s
  have h : ∀ i, (r:ℤ)∣(D • T (q*r)-A) i := by
    intro i
    have t := row.compatible r (q*r) hr (by positivity) (dvd_mul_left _ _) i
    change (r:ℤ)∣D*T (q*r) i-A i
    rw [show D*T (q*r) i-A i=D*(T (q*r) i-T r i)+(D*T r i-A i) by ring]
    exact dvd_add (dvd_mul_of_dvd_right t _) (l i)
  rw [show dot v (D • T q-A)=dot v (D • T (q*r)-A) by
    simp only [dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at *
    linear_combination -D*e]
  exact dot_dvd v h

theorem multiple (row : Row n T) (hq : 0< q) (u : parallel q v (T q))
    (ha : 0< a) (hd : 0< d) (w : 2*d*k≤ a)
    (atAP : ∀ i : ℕ, i≤ k → anchored D A T (a+i*d))
    (nz : dot v (D • T q-A) ≠ 0) (bd : |dot v (D • T q-A)| < (2:ℤ)^k) :
    ∃ r : ℕ, 0< r ∧ r≤ a+k*d ∧ (q:ℤ)^2 ≤ 18*sz v*sz (T (q*r)) := by
  by_contra! small
  have x := small 1 (by decide) (by omega)
  simp only [mul_one] at x
  apply bd.not_ge
  apply common_large (d:=(d:ℤ)) (a:=(a:ℤ)) (by positivity) (by positivity)
    (by exact_mod_cast w) _ nz
  intro i hi
  have hr : 0< a+i*d := by positivity
  have y := small _ hr (Nat.add_le_add_left (Nat.mul_le_mul_right d hi) a)
  have t : 18*sz v*max (sz (T q)) (sz (T (q*(a+i*d)))) < (q:ℤ)^2 := by
    rcases le_total (sz (T q)) (sz (T (q*(a+i*d)))) with b|b
    · rwa [max_eq_right b]
    · rwa [max_eq_left b]
  simpa only [Nat.cast_add,Nat.cast_mul] using
    drop row hq hr u (atAP i hi) (le_max_left _ _) (le_max_right _ _) t

#print axioms drop
#print axioms multiple

end ThreeCubesResearch.Seven
