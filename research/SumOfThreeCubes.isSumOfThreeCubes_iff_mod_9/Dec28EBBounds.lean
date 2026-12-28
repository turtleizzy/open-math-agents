import Dec28EBCubic

namespace ThreeCubesResearch.QuadraticContact

open Polynomial

variable {Y Z : ℚ[X]} {L K σ : ℚ}

private theorem recover {m : ℕ} (h : (Y+Z).natDegree ≤ m) (j : (Y-Z).natDegree ≤ m) :
    Y.natDegree ≤ m ∧ Z.natDegree ≤ m := by
  have a : C (2:ℚ)*Y=(Y+Z)+(Y-Z) := by
    apply Polynomial.funext
    intro t
    simp
    ring
  have b : C (2:ℚ)*Z=(Y+Z)-(Y-Z) := by
    apply Polynomial.funext
    intro t
    simp
    ring
  rw [←natDegree_C_mul (p:=Y) (by norm_num : (2:ℚ)≠0),a,
    ←natDegree_C_mul (p:=Z) (by norm_num : (2:ℚ)≠0),b]
  exact ⟨(natDegree_add_le _ _).trans (max_le h j),(natDegree_sub_le _ _).trans (max_le h j)⟩

theorem linear_degree (u : L ≠ 0)
    (r : ∀ t : ℚ, (Y.eval t)^3+(Z.eval t)^3=L*(1+t+t^2)+K*t^3) :
    Y.natDegree≤1 ∧ Z.natDegree≤1 := by
  have h := evaluation_bound (Y:=Y) (Z:=Z) (κ:=K) (α:=0) (β:=1) u (by simpa using r)
  simp at h
  apply recover <;> omega

theorem quadratic_degree (u : L ≠ 0)
    (r : ∀ t : ℚ, (Y.eval t)^3+(Z.eval t)^3=L*(1+t+t^2)+K*t^3*(t+σ)^3) :
    Y.natDegree≤2 ∧ Z.natDegree≤2 := by
  have h := evaluation_bound (Y:=Y) (Z:=Z) (κ:=K) (α:=1) (β:=σ) u (by simpa using r)
  simp at h
  by_cases j : (Y-Z).natDegree ≤ 2
  · exact recover (by omega) j
  have e : (Y-Z).natDegree = 3 := by omega
  have s := eq_C_of_natDegree_le_zero (p:=Y+Z) (by omega)
  have k (t : ℚ) : Y.eval t + Z.eval t = (Y+Z).coeff 0 := by
    simpa using congrArg (eval t) s
  have nz : (Y+Z).coeff 0 ≠ 0 := by
    intro b
    have q := k 0
    rw [b] at q
    have y := r 0
    rw [eq_neg_of_add_eq_zero_left q] at y
    exact u (by linear_combination -y)
  have w : (Y-Z).coeff 3≠0 := by
    rw [←e,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro z
    simp [z] at e
  exfalso
  apply cubic_impossible (L:=L) (K:=K) (σ:=σ) (b:=(Y-Z).coeff 2)
    (c:=(Y-Z).coeff 1) (d:=(Y-Z).coeff 0) nz w
  intro t
  rw [←decomposition e.le,eval_sub,←k]
  linear_combination 4*r t

#print axioms linear_degree
#print axioms quadratic_degree

end ThreeCubesResearch.QuadraticContact
