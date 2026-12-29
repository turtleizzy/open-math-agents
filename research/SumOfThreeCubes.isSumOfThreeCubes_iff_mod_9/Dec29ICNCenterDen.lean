import Mathlib

/-! Denominators of a linear function evaluated at distinct bounded integers. -/
namespace ThreeCubesResearch.ICN.Center

def prod (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => g 0
  | k+1 => prod g k * g (k+1)

theorem prod_shift (g : ℕ → ℤ) (k : ℕ) :
    prod g (k+1) = prod (fun i => g (i+1)) k * g 0 := by
  induction k with
  | zero => simp [prod]; ring
  | succ k ih =>
    rw [prod,ih,prod]
    ring

theorem denom_dvd (D a b u v L : ℤ) (j g : ℕ → ℤ)
    (co : IsCoprime D (u*a+v*b)) (k : ℕ)
    (dif : ∀ i l : ℕ, i < l → l ≤ k → j l-j i ∣ L)
    (hit : ∀ i : ℕ, i ≤ k → D ∣ g i*(a+b*j i)) :
    D^k ∣ prod g k * L^k := by
  induction k generalizing j g with
  | zero => simp
  | succ k ih =>
    have ini := ih j g (fun i l h t => dif i l h (by omega)) (fun i h => hit i (by omega))
    have fin := ih (fun i => j (i+1)) (fun i => g (i+1))
      (fun i l h t => dif (i+1) (l+1) (by omega) (by omega))
      (fun i h => hit (i+1) (by omega))
    let W := prod g (k+1)*L^k
    have p : D^(k+1) ∣ W*(a+b*j (k+1)) := by
      have r := mul_dvd_mul ini (hit (k+1) le_rfl)
      rw [pow_succ]

      apply (dvd_iff_exists_eq_mul_left).mpr
      obtain ⟨c,hc⟩ := (dvd_iff_exists_eq_mul_left).mp r
      use c
      rw [←hc]
      unfold W
      rw [prod]
      ring
    have q : D^(k+1) ∣ W*(a+b*j 0) := by
      have r := mul_dvd_mul fin (hit 0 (by omega))
      rw [pow_succ]

      apply (dvd_iff_exists_eq_mul_left).mpr
      obtain ⟨c,hc⟩ := (dvd_iff_exists_eq_mul_left).mp r
      use c
      rw [←hc]
      unfold W
      rw [prod_shift]
      ring
    have t : D^(k+1) ∣ W*(j (k+1)-j 0) := by
      apply co.pow_left.dvd_of_dvd_mul_left
      rw [show (u*a+v*b)*(W*(j (k+1)-j 0)) =
          (v-u*j 0)*(W*(a+b*j (k+1))) + (u*j (k+1)-v)*(W*(a+b*j 0)) by ring]
      exact dvd_add (dvd_mul_of_dvd_right p _) (dvd_mul_of_dvd_right q _)
    rw [pow_succ L,←mul_assoc]
    exact dvd_trans t (mul_dvd_mul_left W (dif 0 (k+1) (by omega) le_rfl))

theorem denom_bound {D a b u v L U : ℤ} {j g : ℕ → ℤ}
    (d : 0 < D) (l : 0 < L) (co : IsCoprime D (u*a+v*b)) (k : ℕ)
    (dif : ∀ i r : ℕ, i < r → r ≤ k → j r-j i ∣ L)
    (hit : ∀ i : ℕ, i ≤ k → D ∣ g i*(a+b*j i))
    (bound : ∀ i : ℕ, i ≤ k → 0 < g i ∧ g i ≤ U) :
    D^k ≤ U^(k+1)*L^k := by
  have sz (r : ℕ) (hr : r ≤ k) : 0 < prod g r ∧ prod g r ≤ U^(r+1) := by
    induction r with
    | zero => simpa [prod] using bound 0 hr
    | succ r ih =>
      obtain ⟨pa,ua⟩ := ih (by omega)
      obtain ⟨pb,ub⟩ := bound (r+1) hr
      rw [prod,pow_succ _ (r+1)]
      exact ⟨mul_pos pa pb,mul_le_mul ua ub pb.le (pa.le.trans ua)⟩
  obtain ⟨p,h⟩ := sz k le_rfl
  have bnd := denom_dvd D a b u v L j g co k dif hit
  have q : 0 < D^k := by positivity
  exact (Int.le_of_dvd (mul_pos p (pow_pos l k)) bnd).trans
    (mul_le_mul_of_nonneg_right h (pow_pos l k).le)

#print axioms denom_dvd
#print axioms denom_bound
end ThreeCubesResearch.ICN.Center
