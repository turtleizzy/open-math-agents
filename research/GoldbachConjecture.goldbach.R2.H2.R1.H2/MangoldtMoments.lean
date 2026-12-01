import CharacterMoments
import Mathlib.NumberTheory.Chebyshev

/-! Passage from primitive prime-only moments to the von Mangoldt moments
in the usual large sieve estimates. -/

namespace GoldbachConductor
open Finset DirichletCharacter ArithmeticFunction
noncomputable section

def psiTwist {d : ℕ} (X : ℕ) (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ k ∈ Ioc 0 X, χ (k : ZMod d) * (vonMangoldt k : ℂ)

open Classical in
def psiMoment {d : ℕ} (X : ℕ) (χ : DirichletCharacter ℂ d) : ℝ :=
  ‖psiTwist X χ - if χ = 1 then (X : ℂ) else 0‖

open Classical in
def primitivePsiMoment (n r : ℕ) : ℝ :=
  ∑ ψ : DirichletCharacter ℂ r with ψ.IsPrimitive, psiMoment n ψ

open Classical in
def primitiveCount (r : ℕ) : ℕ :=
  ((univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive)).card

theorem prime_power_twist_cost {d : ℕ} (X : ℕ) (χ : DirichletCharacter ℂ d) :
    ‖psiTwist X χ - thetaTwist X χ‖ ≤ Chebyshev.psi X - Chebyshev.theta X := by
  classical
  have hp : (range (X+1)).filter Nat.Prime = (Ioc 0 X).filter Nat.Prime := by
    ext p
    simp only [mem_filter,mem_range,mem_Ioc]
    constructor
    · rintro ⟨h,hp⟩
      exact ⟨⟨hp.pos,by omega⟩,hp⟩
    · rintro ⟨⟨_,h⟩,hp⟩
      exact ⟨by omega,hp⟩
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, psiTwist, thetaTwist, hp]
  have hpart := sum_filter_add_sum_filter_not (Ioc 0 X) Nat.Prime
    (fun p => χ (p : ZMod d) * (vonMangoldt p : ℂ))
  have hprime : (∑ p ∈ (Ioc 0 X).filter Nat.Prime, χ p * (vonMangoldt p : ℂ)) =
      ∑ p ∈ (Ioc 0 X).filter Nat.Prime, χ p * (Real.log p : ℂ) := by
    apply sum_congr rfl
    intro p hp
    rw [vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rw [hprime] at hpart
  rw [← hpart, add_sub_cancel_left]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro p _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (vonMangoldt_nonneg (n := p))]
  exact mul_le_of_le_one_left (vonMangoldt_nonneg (n := p)) (χ.norm_le_one _)

theorem prime_to_psi_moment {d : ℕ} (X : ℕ) (χ : DirichletCharacter ℂ d) :
    thetaMoment X χ ≤ psiMoment X χ + (Chebyshev.psi X - Chebyshev.theta X) := by
  classical
  have hz (z : ℂ) : ‖thetaTwist X χ - z‖ ≤ ‖psiTwist X χ - z‖ + (Chebyshev.psi X - Chebyshev.theta X) := by
    have ht := norm_sub_le_norm_sub_add_norm_sub (thetaTwist X χ) (psiTwist X χ) z
    have hl := prime_power_twist_cost X χ
    rw [norm_sub_rev (psiTwist X χ) (thetaTwist X χ)] at hl
    linarith
  unfold thetaMoment psiMoment
  split_ifs <;> apply hz

theorem primitive_theta_to_psi (n r : ℕ) : primitiveMoment n r ≤
    primitivePsiMoment n r + primitiveCount r * (Chebyshev.psi n - Chebyshev.theta n) := by
  classical
  let P := (univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive)
  have h := sum_le_sum (s := P) (fun χ _ => prime_to_psi_moment n χ)
  simpa [P,primitiveMoment,primitivePsiMoment,primitiveCount,sum_add_distrib,mul_sub] using h

theorem primitive_count_divisors (d : ℕ) [NeZero d] :
    ∑ r ∈ d.divisors, primitiveCount r ≤ d.totient := by
  classical
  let S := d.divisors.sigma (fun r => (univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive))
  let g : (Σ r : ℕ, DirichletCharacter ℂ r) → DirichletCharacter ℂ d := fun t =>
    if hr : t.1 ∣ d then changeLevel hr t.2 else 1
  have hg : Set.InjOn g (↑S) := by
    rintro ⟨r,χ⟩ hx ⟨s,ψ⟩ hy h
    obtain ⟨hr,hχ⟩ := mem_sigma.mp hx
    obtain ⟨hs,hψ⟩ := mem_sigma.mp hy
    have hrd := Nat.dvd_of_mem_divisors hr
    have hsd := Nat.dvd_of_mem_divisors hs
    have hχp := (mem_filter.mp hχ).2
    have hψp := (mem_filter.mp hψ).2
    have hh : changeLevel hrd χ = changeLevel hsd ψ := by simpa [g,hrd,hsd] using h
    have heq := congrArg conductor hh
    rw [conductor_changeLevel, conductor_changeLevel] at heq
    have hrs : r = s := hχp.symm.trans (heq.trans hψp)
    subst s
    obtain rfl := changeLevel_injective hrd hh
    rfl
  have hcard := card_le_card_of_injOn g (t := univ) (by simp) hg
  have ht : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
    rw [← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
  simpa [S,card_sigma,primitiveCount,ht] using hcard

/-- Each primitive character of a conductor dividing d induces one character at
level d, so their total contribution to the prime-power correction is bounded
by the original total modulus weight. -/
theorem count_weighted_conductors (n D : ℕ) :
    (∑ r ∈ Icc 1 D, conductorWeight n D r * primitiveCount r) ≤
      ∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
        |(ArithmeticFunction.moebius d : ℝ)| * Real.log d := by
  classical
  let R := Icc 1 D
  let S := R.filter (fun d => d.Coprime n)
  let w (d : ℕ) := |(ArithmeticFunction.moebius d : ℝ)| * Real.log d
  have hs {d : ℕ} (hd : d ∈ S) : 0 < d ∧ d ≤ D := mem_Icc.mp (mem_filter.mp hd).1
  have hdiv {d : ℕ} (hd : d ∈ S) : d.divisors = R.filter (· ∣ d) := by
    ext r
    simp only [R, Nat.mem_divisors, mem_filter, mem_Icc]
    exact ⟨fun ⟨h,_⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h (hs hd).1,
      (Nat.le_of_dvd (hs hd).1 h).trans (hs hd).2⟩,h⟩,fun ⟨_,h⟩ => ⟨h,(hs hd).1.ne'⟩⟩
  calc
    _ = ∑ r ∈ R, ∑ d ∈ S, if r ∣ d then w d / d.totient * primitiveCount r else 0 := by
      apply sum_congr rfl
      intro r _
      have hset : (Icc 1 D).filter (fun d => d.Coprime n ∧ r ∣ d) = S.filter (r ∣ ·) := by
        ext d; simp [S,R,and_assoc]
      rw [conductorWeight,hset,sum_mul]
      conv_lhs => rw [sum_filter]
    _ = ∑ d ∈ S, (w d / d.totient) * (∑ r ∈ d.divisors, (primitiveCount r : ℝ)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [hdiv hd, mul_sum]
      conv_rhs => rw [sum_filter]
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      let : NeZero d := ⟨(hs hd).1.ne'⟩
      have hphi : (0:ℝ)<d.totient := by exact_mod_cast Nat.totient_pos.mpr (hs hd).1
      have hc : ∑ r ∈ d.divisors, (primitiveCount r : ℝ) ≤ (d.totient : ℝ) := by
        exact_mod_cast primitive_count_divisors d
      have hh := mul_le_mul_of_nonneg_left hc (div_nonneg
        (mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg _) : 0 ≤ w d) hphi.le)
      rwa [div_mul_cancel₀ _ hphi.ne'] at hh

theorem weighted_prime_to_psi (n D : ℕ) :
    (∑ r ∈ Icc 1 D, conductorWeight n D r * primitiveMoment n r) ≤
      (∑ r ∈ Icc 1 D, conductorWeight n D r * primitivePsiMoment n r) +
      (∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
        |(ArithmeticFunction.moebius d : ℝ)| * Real.log d) *
        (Chebyshev.psi n - Chebyshev.theta n) := by
  classical
  let E := Chebyshev.psi n - Chebyshev.theta n
  have hE : 0 ≤ E := sub_nonneg.mpr (Chebyshev.theta_le_psi _)
  calc
    _ ≤ ∑ r ∈ Icc 1 D, (conductorWeight n D r * primitivePsiMoment n r +
        conductorWeight n D r * primitiveCount r * E) := by
      apply sum_le_sum
      intro r _
      simpa only [E,mul_add,mul_assoc] using mul_le_mul_of_nonneg_left
        (primitive_theta_to_psi n r) (conductor_weight_nonneg n D r)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (count_weighted_conductors n D) hE) _

/-- The large-sieve literature usually estimates von Mangoldt sums. This
range-split formulation displays the exact prime-power correction and uses the
original weighted progression discrepancy on the finite intermediate range. -/
theorem standard_H2_of_tail_psi_moments (Y : ℕ)
    (hfinite : ∀ n : ℕ, 1000000 < n → n ≤ Y → Even n →
      correctedError n 1 0 ≤ (24/125 : ℝ)*n)
    (htail : ∀ n : ℕ, 1000000 < n → Y < n → Even n →
      (∑ r ∈ Icc 1 (cutoff n), conductorWeight n (cutoff n) r * primitivePsiMoment n r) +
      (∑ d ∈ (Icc 1 (cutoff n)).filter (fun d => d.Coprime n),
        |(ArithmeticFunction.moebius d : ℝ)| * Real.log d) *
      (Chebyshev.psi n - Chebyshev.theta n) ≤ (47/250 : ℝ)*n) :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.H2 := by
  apply standard_H2_of_tail_moments Y hfinite
  intro n hn hY he
  exact (weighted_prime_to_psi n _).trans (htail n hn hY he)

#print axioms standard_H2_of_tail_psi_moments
#print axioms weighted_prime_to_psi
#print axioms primitive_theta_to_psi
#print axioms primitive_count_divisors
end
end GoldbachConductor
