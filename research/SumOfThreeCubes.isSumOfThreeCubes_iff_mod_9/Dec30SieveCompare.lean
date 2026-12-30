import Dec30SievePartition

/-! An exceptional sequence covering all split primes would obey incompatible density bounds. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

variable {S T U : Finset ℕ}

variable {L M : ℕ}

variable {C K B : ℕ} {J : ℝ} {E : ℕ → ℕ → Prop}

theorem absorb {w x : ℝ} (a : 0< w)  :
    ∀ᶠ R : ℕ in atTop, (R:ℝ)^2+x*R^14 ≤ w*R^16 := by
  obtain ⟨M,h⟩ := exists_nat_gt ((1+x)/w)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 1] with R i j
  have u : (1:ℝ)≤ R := by exact_mod_cast j
  have v : 1+x≤ w*(R:ℝ)^2 := by
    have l : (M:ℝ)≤ R := by exact_mod_cast i
    have e := (div_lt_iff₀' a).mp h
    exact e.le.trans (mul_le_mul_of_nonneg_left
      (l.trans (by nlinarith)) a.le)
  have z : (R:ℝ)^2 ≤ (R:ℝ)^14 := pow_le_pow_right₀ u (by decide)
  linarith only [z,mul_le_mul_of_nonneg_right v (show 0≤(R:ℝ)^14 by positivity)]

theorem density_cost (u : 0< L) (g : Large L S) (r : Rare E J)
    (t : Trapped E C B L) (k : 0< K) :
    rho S/(2*L.totient) ≤
     (J/K^2 + 192*((C:ℝ)+1)*K*rho S^2 + rho S^2)*65536 := by
  have a := g.primes
  obtain ⟨A,i,j⟩ := dense_classes u g
  let : NeZero (modulus S*L) := ⟨(Nat.mul_pos a.pos u).ne'⟩
  have jp := r.1
  apply j.trans
  apply power_density (D:=0) i.1 (by positivity)
  let x := 64*((C:ℝ)+1+K)*modulus S
  have wp := rho_pos a
  filter_upwards [absorb (w:=rho S^2) (x:=x) (by positivity),eventually_ge_atTop B,eventually_ge_atTop 2] with R h b n
  apply (portion a r i t k b n).trans
  push_cast
  unfold x at h
  linarith only [h]

#print axioms density_cost

end

end ThreeCubesResearch.Sieve
