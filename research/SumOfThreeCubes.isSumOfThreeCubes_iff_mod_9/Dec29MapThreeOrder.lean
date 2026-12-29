import Dec29MapThreeJacobian

/-! Exact powers of the exterior polynomial variable, including product and cube rules. -/
namespace ThreeCubesResearch.MapThree

open Polynomial

variable {K : Type*} [Field K]
noncomputable section
local notation "R" => Polynomial (K[X])

variable {P Q S : Polynomial (K[X])} {m n : ℕ}

structure Vanish (P : R) (n : ℕ) : Prop where
  dvd : X^n ∣ P
  nxt : ¬X^(n+1) ∣ P

theorem Vanish.bound (hp : Vanish P n) (h : X^m ∣ P) : m ≤ n := by
  by_contra hn
  exact hp.nxt ((pow_dvd_pow X (show n+1≤m by omega)).trans h)

theorem exists_order (hp : P ≠ 0) : ∃ n, Vanish P n := by
  refine ⟨P.natTrailingDegree,X_pow_dvd_iff.mpr
    (fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi),?_⟩
  intro h
  exact (trailingCoeff_nonzero_iff_nonzero.mpr hp)
    (X_pow_dvd_iff.mp h _ (Nat.lt_succ_self _))

theorem order_mul_iff : Vanish (X^n*P) n ↔ eval 0 P ≠ 0 := by
  have t : X^(n+1) ∣ X^n*P ↔ X ∣ P := by
    rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
  rw [dvd_X] at t
  exact ⟨fun h hh => h.nxt (t.mpr hh),
    fun h => ⟨dvd_mul_right _ _,fun hh => h (t.mp hh)⟩⟩

theorem Vanish.mul (hp : Vanish P n) (hq : Vanish Q m) : Vanish (P*Q) (n+m) := by
  obtain ⟨p,ep⟩ := hp.dvd
  obtain ⟨q,eq⟩ := hq.dvd
  rw [ep] at hp
  rw [eq] at hq
  rw [ep,eq,mul_mul_mul_comm,← pow_add,order_mul_iff,eval_mul]
  exact mul_ne_zero (order_mul_iff.mp hp) (order_mul_iff.mp hq)

theorem Vanish.sq (hp : Vanish P n) : Vanish (P^2) (2*n) := by
  rw [pow_two,two_mul]
  exact hp.mul hp

theorem Vanish.cube (hp : Vanish P n) : Vanish (P^3) (3*n) := by
  rw [show P^3=P^2*P by ring,show 3*n=2*n+n by omega]
  exact hp.sq.mul hp

theorem order_zero (hp : eval 0 P ≠ 0) : Vanish P 0 := by
  simpa using (order_mul_iff (n:=0)).mpr hp

theorem order_X : Vanish (X : R) 1 := by
  simpa using (order_mul_iff (n:=1) (P:=(1:R))).mpr (by simp)

theorem root_order (hp : X^(3*n) ∣ P^3) : X^n ∣ P := by
  by_cases hz : P=0
  · rw [hz]; exact dvd_zero _
  obtain ⟨m,hm⟩ := exists_order hz
  have hd := hm.cube.bound hp
  exact (pow_dvd_pow X (show n≤m by omega)).trans hm.dvd

theorem power_bound (h : X^m ∣ P) (le : n≤m) : X^n ∣ P :=
  (pow_dvd_pow X le).trans h

#print axioms Vanish.mul
#print axioms exists_order
#print axioms root_order
end

end ThreeCubesResearch.MapThree
