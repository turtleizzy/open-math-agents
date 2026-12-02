import FormalConjectures.Wikipedia.SumOfThreeCubes

/-!
# Good-reduction asymptotic cancellation for sums of three cubes

Every admissible integer n (not 4 or 5 mod 9) admits an exact rational
representation by three cubes whose positive common denominator D is coprime to
any prescribed positive integer M. In particular, taking M = B! * |n| for a
chosen threshold B >= 3 gives a denominator D whose prime factors all exceed B
and do not divide n, eliminating both the ramified prime 3 and all primes of
bad reduction. Peeling off one full prime power p^e || D at a time reduces the
conjecture to asymptotic good-reduction prime-power cancellation in the split
(p ≡ 1 mod 3) and inert (p ≡ 2 mod 3) regimes.
-/

namespace OMA.R_SumOfThreeCubes_isSumOfThreeCubes_iff_mod_9_R3

open Polynomial SumOfThreeCubes

def H1 : Prop := ∃ B : ℕ, ∀ (p e : ℕ) (m : ℤ),
    p.Prime → B < p → p % 3 = 1 → ¬(p : ℤ) ∣ m →
    IsSumOfThreeCubes ((p : ℤ) ^ (3 * e) * m) → IsSumOfThreeCubes m

def H2 : Prop := ∃ B : ℕ, ∀ (p e : ℕ) (m : ℤ),
    p.Prime → B < p → p % 3 = 2 → ¬(p : ℤ) ∣ m →
    IsSumOfThreeCubes ((p : ℤ) ^ (3 * e) * m) → IsSumOfThreeCubes m

theorem richmond_identity (k s : ℤ) :
    IsSumOfThreeCubes ((s ^ 2 * (s ^ 6 - k * s ^ 3 + k ^ 2)) ^ 3 * (9 * k)) := by
  let H := s ^ 6 - k * s ^ 3 + k ^ 2
  refine ⟨(s ^ 3 + k) * H, 3 * k * s ^ 6 - s ^ 9 - k ^ 3, 3 * k * s ^ 3 * (s ^ 3 - k), ?_⟩
  dsimp only [H]
  ring

theorem mod_two_norm : ∀ x : ZMod 2, 1 - x + x ^ 2 ≠ 0 := by decide

theorem opposite {k : ℤ} {p : ℕ} (hp : p.Prime)
    (h : (1 - (k : ZMod p) + (k : ZMod p) ^ 2) = 0) :
    (1 + (k : ZMod p) + (k : ZMod p) ^ 2) ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro e
  have he : 2 * (k : ZMod p) = 0 := by linear_combination e - h
  rcases mul_eq_zero.mp he with h2 | hk
  · have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 h2
    have ep := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd
    subst p
    exact mod_two_norm _ h
  · simp [hk] at h

theorem avoids_prime (k : ℤ) (m p : ℕ) (hp : p.Prime) (hle : p ≤ m + 3) :
    let s : ℤ := 2 * (1 - k + k ^ 2) ^ ((m + 3).factorial) - 1
    (s : ZMod p) ≠ 0 ∧ ((s ^ 6 - k * s ^ 3 + k ^ 2 : ℤ) : ZMod p) ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hE : (m + 3).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hp2 := hp.two_le
  have hdiv : p - 1 ∣ (m + 3).factorial := Nat.dvd_factorial (by omega) (by omega)
  dsimp only
  by_cases h : (1 - (k : ZMod p) + (k : ZMod p) ^ 2) = 0
  · have hs : ((2 * (1 - k + k ^ 2) ^ ((m + 3).factorial) - 1 : ℤ) : ZMod p) = -1 := by
      push_cast
      rw [show (1 : ZMod p) - (k : ZMod p) + (k : ZMod p) ^ 2 = 0 from h, zero_pow hE]
      ring
    constructor
    · rw [hs]; simp
    · have he := opposite hp h
      push_cast
      have hs' : 2 * (1 - (k : ZMod p) + (k : ZMod p) ^ 2) ^ (m + 3).factorial - 1 = -1 := by
        simpa using hs
      rw [hs']
      convert he using 1; ring
  · have hpow : (1 - (k : ZMod p) + (k : ZMod p) ^ 2) ^ ((m + 3).factorial) = 1 := by
      obtain ⟨j, hj⟩ := hdiv
      rw [hj, pow_mul, ZMod.pow_card_sub_one_eq_one h, one_pow]
    have hs : ((2 * (1 - k + k ^ 2) ^ ((m + 3).factorial) - 1 : ℤ) : ZMod p) = 1 := by
      push_cast
      rw [hpow]
      ring
    constructor
    · rw [hs]; exact one_ne_zero
    · push_cast
      have hs' : 2 * (1 - (k : ZMod p) + (k : ZMod p) ^ 2) ^ (m + 3).factorial - 1 = 1 := by
        simpa using hs
      rw [hs']
      simpa using h

theorem choose_parameter (k : ℤ) (m : ℕ) (hm : 0 < m) :
    ∃ s : ℤ, 0 < s ^ 2 * (s ^ 6 - k * s ^ 3 + k ^ 2) ∧
      IsCoprime (m : ℤ) (s ^ 2 * (s ^ 6 - k * s ^ 3 + k ^ 2)) := by
  let s : ℤ := 2 * (1 - k + k ^ 2) ^ ((m + 3).factorial) - 1
  let D : ℤ := s ^ 2 * (s ^ 6 - k * s ^ 3 + k ^ 2)
  have hs : s ≠ 0 := by dsimp [s]; omega
  have hF : 0 < s ^ 6 - k * s ^ 3 + k ^ 2 := by
    have h := sq_nonneg (s ^ 3 - 2 * k)
    have hs6 : 0 < s ^ 6 := by simpa [← pow_mul] using pow_pos (sq_pos_of_ne_zero hs) 3
    nlinarith
  refine ⟨s, mul_pos (sq_pos_of_ne_zero hs) hF, ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
  change m.Coprime D.natAbs
  apply Nat.coprime_of_dvd
  intro p hp hpm hpd
  obtain ⟨hs', hF'⟩ := avoids_prime k m p hp (by have := Nat.le_of_dvd hm hpm; omega)
  have hd : (p : ℤ) ∣ D := Int.natAbs_dvd_natAbs.mp (by simpa using hpd)
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd D p).2 hd
  let _ : Fact p.Prime := ⟨hp⟩
  change ((s ^ 2 * (s ^ 6 - k * s ^ 3 + k ^ 2) : ℤ) : ZMod p) = 0 at he
  rw [Int.cast_mul, Int.cast_pow] at he
  exact mul_ne_zero (pow_ne_zero 2 hs') hF' he

theorem avoid_nine (k : ℤ) (m : ℕ) (hm : 0 < m) :
    ∃ D : ℤ, 0 < D ∧ IsCoprime (m : ℤ) D ∧ IsSumOfThreeCubes (D ^ 3 * (9 * k)) := by
  obtain ⟨s, hpos, hcop⟩ := choose_parameter k m hm
  exact ⟨_, hpos, hcop, richmond_identity k s⟩

theorem chord_on {n : ℤ} {P Q : Fin 4 → ℤ}
    (hp : P 0 ^ 3 + P 1 ^ 3 + P 2 ^ 3 = n * P 3 ^ 3)
    (hq : Q 0 ^ 3 + Q 1 ^ 3 + Q 2 ^ 3 = n * Q 3 ^ 3) :
    let u := Q 0 ^ 2 * P 0 + Q 1 ^ 2 * P 1 + Q 2 ^ 2 * P 2 - n * Q 3 ^ 2 * P 3
    let v := P 0 ^ 2 * Q 0 + P 1 ^ 2 * Q 1 + P 2 ^ 2 * Q 2 - n * P 3 ^ 2 * Q 3
    (u * P 0 - v * Q 0) ^ 3 + (u * P 1 - v * Q 1) ^ 3 + (u * P 2 - v * Q 2) ^ 3 =
      n * (u * P 3 - v * Q 3) ^ 3 := by
  intro u v
  have h : u * (P 0 ^ 2 * Q 0 + P 1 ^ 2 * Q 1 + P 2 ^ 2 * Q 2 - n * P 3 ^ 2 * Q 3) -
      v * (Q 0 ^ 2 * P 0 + Q 1 ^ 2 * P 1 + Q 2 ^ 2 * P 2 - n * Q 3 ^ 2 * P 3) = 0 := by
    dsimp only [u, v]; ring
  linear_combination u ^ 3 * hp - v ^ 3 * hq - 3 * u * v * h

theorem split_three {d : ℤ} (hd : d ≠ 0) : ∃ k : ℕ, ∃ u : ℤ, ¬3 ∣ u ∧ d = 3 ^ k * u := by
  obtain ⟨a, ha | ha⟩ := Int.eq_nat_or_neg d <;> subst d
  · obtain ⟨k, u, hu, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show a ≠ 0 by omega) 3 (by decide)
    exact ⟨k, u, by exact_mod_cast hu, by exact_mod_cast he⟩
  · obtain ⟨k, u, hu, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show a ≠ 0 by omega) 3 (by decide)
    exact ⟨k, -(u : ℤ), by rw [Int.dvd_neg]; exact_mod_cast hu, by rw [he]; push_cast; ring⟩

theorem local_value {m d u v t s : ℤ} (hd : d ≠ 0)
    (f : ℤ[X]) (hs : f.eval s = d * u) (ht : m * d ∣ t - s)
    (hv : f.eval t = d * v) : u ≡ v [ZMOD m] := by
  have h := ht.trans (sub_dvd_eval_sub t s f)
  obtain ⟨b, hb⟩ := h
  rw [hv, hs] at hb
  apply Int.modEq_of_dvd
  refine ⟨b, ?_⟩
  apply mul_left_cancel₀ hd
  linear_combination hb

theorem coprime_congr {m u v : ℤ} (h : u ≡ v [ZMOD m]) (hu : IsCoprime m u) :
    IsCoprime m v := by
  obtain ⟨z, hz⟩ := h.dvd
  obtain ⟨a, b, hab⟩ := hu
  exact ⟨a - b * z, b, by linear_combination hab + b * hz⟩

theorem join_endpoints {n m a b : ℤ} (F : Fin 4 → ℤ[X]) (P Q : Fin 4 → ℤ)
    (hF : ∀ t : ℤ, (F 0).eval t ^ 3 + (F 1).eval t ^ 3 + (F 2).eval t ^ 3 = n * (F 3).eval t ^ 3)
    (h0 : ∀ i : Fin 4, (F i).eval 0 = a * P i)
    (h1 : ∀ i : Fin 4, (F i).eval 1 = b * Q i) (ha : a ≠ 0) (hb : b ≠ 0)
    (hm : IsCoprime 3 m) (hP : IsCoprime m (P 3)) (hQ : ¬3 ∣ Q 3) :
    ∃ D : ℤ, IsCoprime (3 * m) D ∧ IsSumOfThreeCubes (D ^ 3 * n) := by
  obtain ⟨j, u, hu, he⟩ := split_three ha
  obtain ⟨k, v, hv, hf⟩ := split_three hb
  have hU : u ≠ 0 := by intro h; simp [he, h] at ha
  let w : ℤ := 3 ^ k
  have hw : w ≠ 0 := pow_ne_zero _ (by decide)
  have p3 : Prime (3 : ℤ) := by norm_num
  have h3u := p3.coprime_iff_not_dvd.2 hu
  have hwu : IsCoprime u w := h3u.symm.pow_right
  have hcrt : IsCoprime (m * u) (3 * w) :=
    (hm.symm.mul_left h3u.symm).mul_right ((hm.symm.mul_left h3u.symm).pow_right)
  obtain ⟨c, e, hce⟩ := hcrt
  let t := (m * u) * c
  have ht0 : m * u ∣ t - 0 := ⟨c, by simp [t]⟩
  have ht1 : 3 * w ∣ t - 1 := ⟨-e, by dsimp [t, w] at *; linear_combination hce⟩
  have hx0 (i : Fin 4) : (F i).eval 0 = u * (3 ^ j * P i) := by
    have h := h0 i
    rw [he] at h
    linear_combination h
  have hx1 (i : Fin 4) : (F i).eval 1 = w * (v * Q i) := by
    have h := h1 i
    rw [hf] at h
    dsimp only [w]
    linear_combination h
  have hdiv (i : Fin 4) : u * w ∣ (F i).eval t := by
    apply hwu.mul_dvd
    · have h := (dvd_mul_left u m).trans (ht0.trans (sub_dvd_eval_sub t 0 (F i)))
      exact (dvd_sub_left (hx0 i ▸ dvd_mul_right _ _)).mp h
    · have h := (dvd_mul_left w 3).trans (ht1.trans (sub_dvd_eval_sub t 1 (F i)))
      exact (dvd_sub_left (hx1 i ▸ dvd_mul_right _ _)).mp h
  choose G hG using hdiv
  have hmg : IsCoprime m (w * G 3) := by
    apply coprime_congr (local_value hU (F 3) (hx0 3) ht0 (by rw [hG 3]; ring))
    exact hm.symm.pow_right.mul_right hP
  have h3g : IsCoprime 3 (u * G 3) := by
    apply coprime_congr (local_value hw (F 3) (hx1 3) ht1 (by rw [hG 3]; ring))
    exact (p3.coprime_iff_not_dvd.2 hv).mul_right (p3.coprime_iff_not_dvd.2 hQ)
  refine ⟨G 3, h3g.of_mul_right_right.mul_left hmg.of_mul_right_right, G 0, G 1, G 2, ?_⟩
  have h := hF t
  simp only [hG] at h
  apply mul_left_cancel₀ (pow_ne_zero 3 (mul_ne_zero hU hw))
  linear_combination -h

theorem pair_nonzero {n : ℤ} {P : Fin 4 → ℤ} (hn : ¬∃ z : ℤ, n = z ^ 3)
    (hD : P 3 ≠ 0) (hP : P 0 ^ 3 + P 1 ^ 3 + P 2 ^ 3 = n * P 3 ^ 3) : P 0 + P 1 ≠ 0 := by
  intro he
  have h1 : P 1 = -P 0 := by omega
  rw [h1] at hP
  have h : P 2 ^ 3 = P 3 ^ 3 * n := by linear_combination hP
  have hd3 : P 3 ^ 3 ∣ P 2 ^ 3 := ⟨n, h⟩
  have hd := Int.natAbs_dvd_natAbs.mpr hd3
  simp only [Int.natAbs_pow] at hd
  have hz := Int.natAbs_dvd_natAbs.mp ((Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).1 hd)
  obtain ⟨z, hz⟩ := hz
  apply hn
  refine ⟨z, ?_⟩
  rw [hz, mul_pow] at h
  exact (mul_left_cancel₀ (pow_ne_zero 3 hD) h).symm

theorem combine_paths {n m : ℤ} (hm : IsCoprime 3 m)
    (hA : ∃ (A : Fin 4 → ℤ[X]) (P : Fin 4 → ℤ) (e a : ℤ), e ≠ 0 ∧ a ≠ 0 ∧
      (∀ t : ℤ, (A 0).eval t ^ 3 + (A 1).eval t ^ 3 + (A 2).eval t ^ 3 = n * (A 3).eval t ^ 3) ∧
      (A 0).eval 0 = e ∧ (A 1).eval 0 = -e ∧ (A 2).eval 0 = 0 ∧ (A 3).eval 0 = 0 ∧
      (∀ i : Fin 4, (A i).eval 1 = a * P i) ∧ IsCoprime (3 : ℤ) (P 3) ∧ P 3 ≠ 0)
    (hB : ∃ (B : Fin 4 → ℤ[X]) (Q : Fin 4 → ℤ) (f b : ℤ), f ≠ 0 ∧ b ≠ 0 ∧
      (∀ t : ℤ, (B 0).eval t ^ 3 + (B 1).eval t ^ 3 + (B 2).eval t ^ 3 = n * (B 3).eval t ^ 3) ∧
      (B 0).eval 0 = f ∧ (B 1).eval 0 = -f ∧ (B 2).eval 0 = 0 ∧ (B 3).eval 0 = 0 ∧
      (∀ i : Fin 4, (B i).eval 1 = b * Q i) ∧ IsCoprime m (Q 3) ∧ Q 3 ≠ 0) :
    ∃ D : ℤ, IsCoprime (3 * m) D ∧ IsSumOfThreeCubes (D ^ 3 * n) := by
  by_cases hn : ∃ z : ℤ, n = z ^ 3
  · obtain ⟨z, rfl⟩ := hn
    exact ⟨1, isCoprime_one_right, z, 0, 0, by ring⟩
  obtain ⟨A, P, e, a, he, ha, hAon, A00, A10, A20, A30, A1, hP, hPd⟩ := hA
  obtain ⟨B, Q, f, b, hf, hb, hBon, B00, B10, B20, B30, B1, hQ, hQd⟩ := hB
  have hPon : P 0 ^ 3 + P 1 ^ 3 + P 2 ^ 3 = n * P 3 ^ 3 := by
    have h := hAon 1
    simp only [A1] at h
    apply mul_left_cancel₀ (pow_ne_zero 3 ha)
    linear_combination h
  have hQon : Q 0 ^ 3 + Q 1 ^ 3 + Q 2 ^ 3 = n * Q 3 ^ 3 := by
    have h := hBon 1
    simp only [B1] at h
    apply mul_left_cancel₀ (pow_ne_zero 3 hb)
    linear_combination h
  have eP := pair_nonzero hn hPd hPon
  have eQ := pair_nonzero hn hQd hQon
  let R : Fin 4 → ℤ[X] := fun i => (B i).comp (1 - X)
  have hR (i : Fin 4) (t : ℤ) : (R i).eval t = (B i).eval (1 - t) := by
    simp [R, eval_comp]
  let U : ℤ[X] := R 0 ^ 2 * A 0 + R 1 ^ 2 * A 1 + R 2 ^ 2 * A 2 - C n * R 3 ^ 2 * A 3
  let V : ℤ[X] := A 0 ^ 2 * R 0 + A 1 ^ 2 * R 1 + A 2 ^ 2 * R 2 - C n * A 3 ^ 2 * R 3
  let F : Fin 4 → ℤ[X] := fun i => U * A i - V * R i
  have hF (t : ℤ) : (F 0).eval t ^ 3 + (F 1).eval t ^ 3 + (F 2).eval t ^ 3 = n * (F 3).eval t ^ 3 := by
    have hc := chord_on (P := fun i => (A i).eval t) (Q := fun i => (B i).eval (1 - t))
      (hAon t) (hBon (1 - t))
    simpa [F, U, V, hR] using hc
  let swQ : Fin 4 → ℤ := ![Q 1, Q 0, Q 2, Q 3]
  let swP : Fin 4 → ℤ := ![P 1, P 0, P 2, P 3]
  let c : ℤ := -e ^ 2 * (b * Q 0 + b * Q 1) * b
  let d : ℤ := f ^ 2 * (a * P 0 + a * P 1) * a
  have hc : c ≠ 0 := by
    dsimp only [c]; rw [← mul_add]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ he)) (mul_ne_zero hb eQ)) hb
  have hd : d ≠ 0 := by
    dsimp only [d]; rw [← mul_add]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hf) (mul_ne_zero ha eP)) ha
  have h0 (i : Fin 4) : (F i).eval 0 = c * swQ i := by
    fin_cases i <;>
      simp [F, U, V, hR, A00, A10, A20, A30, B1, c, swQ] <;> ring
  have h1 (i : Fin 4) : (F i).eval 1 = d * swP i := by
    fin_cases i <;>
      simp [F, U, V, hR, B00, B10, B20, B30, A1, d, swP] <;> ring
  exact join_endpoints F swQ swP hF h0 h1 hc hd hm hQ
    ((show Prime (3 : ℤ) by norm_num).coprime_iff_not_dvd.1 hP)

theorem with_seed {A : Fin 4 → ℤ[X]} {n s e j : ℤ} (he : e ≠ 0) (hj : j ≠ 0)
    (hs : ¬3 ∣ s)
    (hid : ∀ v : ℤ, (A 0).eval v ^ 3 + (A 1).eval v ^ 3 + (A 2).eval v ^ 3 = v * (A 3).eval v ^ 3)
    (he0 : (A 0).eval 0 = e ∧ (A 1).eval 0 = -e ∧ (A 2).eval 0 = 0)
    (hdiv : ∀ i : Fin 4, j ∣ (A i).eval (n * s ^ 3))
    (hunit : ¬3 * j ∣ (A 3).eval (n * s ^ 3)) :
    ∃ (F : Fin 4 → ℤ[X]) (P : Fin 4 → ℤ) (e₀ a₀ : ℤ), e₀ ≠ 0 ∧ a₀ ≠ 0 ∧
      (∀ t : ℤ, (F 0).eval t ^ 3 + (F 1).eval t ^ 3 + (F 2).eval t ^ 3 = n * (F 3).eval t ^ 3) ∧
      (F 0).eval 0 = e₀ ∧ (F 1).eval 0 = -e₀ ∧ (F 2).eval 0 = 0 ∧ (F 3).eval 0 = 0 ∧
      (∀ i : Fin 4, (F i).eval 1 = a₀ * P i) ∧ IsCoprime (3 : ℤ) (P 3) ∧ P 3 ≠ 0 := by
  choose q hq using hdiv
  let F : Fin 4 → ℤ[X] := fun i =>
    (A i).comp (C n * (C s * X) ^ 3) * (if i = 3 then C s * X else 1)
  have hFeval (i : Fin 4) (t : ℤ) :
      (F i).eval t = (A i).eval (n * (s * t) ^ 3) * (if i = 3 then s * t else 1) := by
    by_cases h : i = 3 <;> simp [h, F, eval_comp]
  let Q : Fin 4 → ℤ := fun i => q i * (if i = 3 then s else 1)
  have hud : ¬3 ∣ q 3 := by
    rintro ⟨v, hv⟩; apply hunit; exact ⟨v, by rw [hq 3, hv]; ring⟩
  have p3 : Prime (3 : ℤ) := by norm_num
  have hD : ¬3 ∣ Q 3 := by
    simpa [Q] using fun h => (p3.dvd_mul.mp h).elim hud hs
  refine ⟨F, Q, e, j, he, hj, ?_, ?_, ?_, ?_, ?_, ?_, p3.coprime_iff_not_dvd.2 hD, ?_⟩
  · intro t
    simp only [hFeval]
    have h := hid (n * (s * t) ^ 3)
    simpa [mul_pow, mul_assoc, mul_left_comm, mul_comm] using h
  · simp [hFeval, he0]
  · simp [hFeval, he0]
  · simp [hFeval, he0]
  · simp [hFeval]
  · intro i
    rw [hFeval]
    by_cases hi : i = 3 <;> simp [hi, Q, hq, mul_assoc]
  · rintro h; exact hD (h ▸ dvd_zero _)

set_option maxHeartbeats 2000000 in
theorem access1 {n s : ℤ} (hs : ¬3 ∣ s) (hc : n * s ^ 3 ≡ 1 [ZMOD 27]) :
    ∃ (F : Fin 4 → ℤ[X]) (P : Fin 4 → ℤ) (e₀ a₀ : ℤ), e₀ ≠ 0 ∧ a₀ ≠ 0 ∧
      (∀ t : ℤ, (F 0).eval t ^ 3 + (F 1).eval t ^ 3 + (F 2).eval t ^ 3 = n * (F 3).eval t ^ 3) ∧
      (F 0).eval 0 = e₀ ∧ (F 1).eval 0 = -e₀ ∧ (F 2).eval 0 = 0 ∧ (F 3).eval 0 = 0 ∧
      (∀ i : Fin 4, (F i).eval 1 = a₀ * P i) ∧ IsCoprime (3 : ℤ) (P 3) ∧ P 3 ≠ 0 := by
  obtain ⟨t, ht⟩ := hc.symm.dvd
  have hv : n * s ^ 3 = 1 + 27 * t := by omega
  let poly : List ℤ → ℤ[X] := fun coeff => coeff.foldl (fun f c => X * f + C c) 0
  let A : Fin 4 → ℤ[X] := ![
    poly [-1, -212, 9552, 12640, 85184],
    poly [1, 212, 6000, -28192, -85184],
    poly [-324, -1296, -59616, 0],
    poly [36, -3672, 12096, -69696]]
  apply with_seed (A := A) (e := 85184) (j := 2187) (by decide) (by decide) hs
  · intro v; simp [A, poly, List.foldl]; ring
  · refine ⟨?_, ?_, ?_⟩ <;> simp [A, poly, List.foldl]
  · intro i; rw [hv]; fin_cases i <;> simp [A, poly, List.foldl] <;> ring_nf <;> omega
  · rw [hv]; simp [A, poly, List.foldl]; ring_nf; omega

set_option maxHeartbeats 2000000 in
theorem access2 {n s : ℤ} (hs : ¬3 ∣ s) (hc : n * s ^ 3 ≡ 2 [ZMOD 9]) :
    ∃ (F : Fin 4 → ℤ[X]) (P : Fin 4 → ℤ) (e₀ a₀ : ℤ), e₀ ≠ 0 ∧ a₀ ≠ 0 ∧
      (∀ t : ℤ, (F 0).eval t ^ 3 + (F 1).eval t ^ 3 + (F 2).eval t ^ 3 = n * (F 3).eval t ^ 3) ∧
      (F 0).eval 0 = e₀ ∧ (F 1).eval 0 = -e₀ ∧ (F 2).eval 0 = 0 ∧ (F 3).eval 0 = 0 ∧
      (∀ i : Fin 4, (F i).eval 1 = a₀ * P i) ∧ IsCoprime (3 : ℤ) (P 3) ∧ P 3 ≠ 0 := by
  obtain ⟨t, ht⟩ := hc.symm.dvd
  have hv : n * s ^ 3 = 2 + 9 * t := by omega
  let poly : List ℤ → ℤ[X] := fun coeff => coeff.foldl (fun f c => X * f + C c) 0
  let A : Fin 4 → ℤ[X] := ![
    poly [-1, 3, 3, 97, -654, 3495, 1331],
    poly [1, -3, -3, -97, 654, 3066, -1331],
    poly [-81, 486, -972, 648, 0],
    poly [27, -297, 1134, 351, 3267]]
  apply with_seed (A := A) (e := 1331) (j := 6561) (by decide) (by decide) hs
  · intro v; simp [A, poly, List.foldl]; ring
  · refine ⟨?_, ?_, ?_⟩ <;> simp [A, poly, List.foldl]
  · intro i; rw [hv]; fin_cases i <;> simp [A, poly, List.foldl] <;> ring_nf <;> omega
  · rw [hv]; simp [A, poly, List.foldl]; ring_nf; omega

set_option maxHeartbeats 2000000 in
theorem access3 {n s : ℤ} (hs : ¬3 ∣ s) (hc : n * s ^ 3 ≡ 3 [ZMOD 243]) :
    ∃ (F : Fin 4 → ℤ[X]) (P : Fin 4 → ℤ) (e₀ a₀ : ℤ), e₀ ≠ 0 ∧ a₀ ≠ 0 ∧
      (∀ t : ℤ, (F 0).eval t ^ 3 + (F 1).eval t ^ 3 + (F 2).eval t ^ 3 = n * (F 3).eval t ^ 3) ∧
      (F 0).eval 0 = e₀ ∧ (F 1).eval 0 = -e₀ ∧ (F 2).eval 0 = 0 ∧ (F 3).eval 0 = 0 ∧
      (∀ i : Fin 4, (F i).eval 1 = a₀ * P i) ∧ IsCoprime (3 : ℤ) (P 3) ∧ P 3 ≠ 0 := by
  obtain ⟨t, ht⟩ := hc.symm.dvd
  have hv : n * s ^ 3 = 3 + 243 * t := by omega
  let poly : List ℤ → ℤ[X] := fun coeff => coeff.foldl (fun f c => X * f + C c) 0
  let A : Fin 4 → ℤ[X] := ![
    poly [46656000000000000000000, -18061330635364320000000000, 3166806152249143434396431992,
      -332671034793537653406459646320, 23329482030943234922583159056100,
      -1151149629332001726440550511908840, 41001558370709715825495111733693230,
      -1062695249848288151906822496987492618, 19901808576005895921662010142560543465,
      -262767189491629490850536195265887546400, 2322794437661724912919091265714772548480,
      -12348486935868951439690115844908991682560, 29869291330280591026706963296680648019968],
    poly [-46656000000000000000000, 18061330635364320000000000, -3166802792177265448452431992,
      332670180287403899255913646320, -23329392338363599364225896556100,
      1151144368386800549283397786533840, -41001364942724810382799447997068230,
      1062690569911081666418100979721367618, -19901733333991515586852114429239168465,
      262766407892154466234198262739992546400, -2322789644561800807653094010427100548480,
      12348473646892312875055661438314239682560, -29869291330280591026706963296680648019968],
    poly [83985467155200000000000, -25579092275697945427207200, 3454869273687836779203534600,
      -272797547261714572660908301800, 13960283480464990709692350788400,
      -484303864541399657368544550895200, 11545796742514944530615623361986650,
      -186938235701333669372437031862348450, 1968835561372937233300812258342207600,
      -12188553769380374848621868806208188800, 33702184166421023868064208248751846400, 0],
    poly [27995932800000000000000, -9346424477991695913600000, 1401358427090871155315287200,
      -124662491854813165811622474600, 7316677649147266679985310321800,
      -297718633640189746823453753423400, 8576202886737926732216807730325200,
      -175010495457033790335068642879765400, 2480828617836142477673396036994772200,
      -23277547958338385329781679733598097600, 130178546900284946778866059345626508800,
      -328867439315472504607978999402287206400]]
  apply with_seed (A := A) (e := 29869291330280591026706963296680648019968)
    (j := 22876792454961) (by decide) (by decide) hs
  · intro v; simp [A, poly, List.foldl]; ring
  · refine ⟨?_, ?_, ?_⟩ <;> simp [A, poly, List.foldl]
  · intro i; rw [hv]; fin_cases i <;> simp [A, poly, List.foldl] <;> ring_nf <;> omega
  · rw [hv]; simp [A, poly, List.foldl]; ring_nf; omega

set_option maxHeartbeats 2000000 in
theorem access6 {n s : ℤ} (hs : ¬3 ∣ s) (hc : n * s ^ 3 ≡ 6 [ZMOD 81]) :
    ∃ (F : Fin 4 → ℤ[X]) (P : Fin 4 → ℤ) (e₀ a₀ : ℤ), e₀ ≠ 0 ∧ a₀ ≠ 0 ∧
      (∀ t : ℤ, (F 0).eval t ^ 3 + (F 1).eval t ^ 3 + (F 2).eval t ^ 3 = n * (F 3).eval t ^ 3) ∧
      (F 0).eval 0 = e₀ ∧ (F 1).eval 0 = -e₀ ∧ (F 2).eval 0 = 0 ∧ (F 3).eval 0 = 0 ∧
      (∀ i : Fin 4, (F i).eval 1 = a₀ * P i) ∧ IsCoprime (3 : ℤ) (P 3) ∧ P 3 ≠ 0 := by
  obtain ⟨t, ht⟩ := hc.symm.dvd
  have hv : n * s ^ 3 = 6 + 81 * t := by omega
  let poly : List ℤ → ℤ[X] := fun coeff => coeff.foldl (fun f c => X * f + C c) 0
  let A : Fin 4 → ℤ[X] := ![
    poly [-1, 45702, 54307800, -327833352, 4071276918, -10642843044, 101360241648,
      -308403794088, 2705860135971, -9404927398962, 39670503253344, -87978271908240,
      177394393579968, -213469722560304, 118891599664320, -66276797894208, -18075490334784],
    poly [1, -45702, -20140056, 179257320, 19532826, -5352927444, 90320370624,
      -337818541680, 1668284765901, -2043778518198, 7539696601776, 2883169461672,
      24113850522624, 2589001987824, 43787813348736, -96402615118848, 18075490334784],
    poly [24624, -58333932, 468252738, -6884632260, 42926379138, -329888418444,
      1398135649950, -6390024617772, 17203037462550, -49777225694712, 81236942823240,
      -158479430538528, 162173183574096, -202847169312576, 24100653779712, 0],
    poly [468, 8463150, -253974852, 2834942490, -25730991036, 160065239670, -901954185660,
      3618917994006, -13402118640744, 32724653705316, -75043525157712, 80789205906504,
      -88414521196320, -68582724644736, 48201307559424, -54226471004352]]
  apply with_seed (A := A) (e := -18075490334784) (j := 68630377364883) (by decide) (by decide) hs
  · intro v; simp [A, poly, List.foldl]; ring
  · refine ⟨?_, ?_, ?_⟩ <;> simp [A, poly, List.foldl]
  · intro i; rw [hv]; fin_cases i <;> simp [A, poly, List.foldl] <;> ring_nf <;> omega
  · rw [hv]; simp [A, poly, List.foldl]; ring_nf; omega

set_option maxHeartbeats 2000000 in
theorem access12 {n s : ℤ} (hs : ¬3 ∣ s) (hc : n * s ^ 3 ≡ 12 [ZMOD 81]) :
    ∃ (F : Fin 4 → ℤ[X]) (P : Fin 4 → ℤ) (e₀ a₀ : ℤ), e₀ ≠ 0 ∧ a₀ ≠ 0 ∧
      (∀ t : ℤ, (F 0).eval t ^ 3 + (F 1).eval t ^ 3 + (F 2).eval t ^ 3 = n * (F 3).eval t ^ 3) ∧
      (F 0).eval 0 = e₀ ∧ (F 1).eval 0 = -e₀ ∧ (F 2).eval 0 = 0 ∧ (F 3).eval 0 = 0 ∧
      (∀ i : Fin 4, (F i).eval 1 = a₀ * P i) ∧ IsCoprime (3 : ℤ) (P 3) ∧ P 3 ≠ 0 := by
  obtain ⟨t, ht⟩ := hc.symm.dvd
  have hv : n * s ^ 3 = 12 + 81 * t := by omega
  let poly : List ℤ → ℤ[X] := fun coeff => coeff.foldl (fun f c => X * f + C c) 0
  let A : Fin 4 → ℤ[X] := ![
    poly [32768, -114487808, 179324125248, -163640168509208, 94212801618155099,
      -34068065148053892432, 6735472931071849947984, -106150984040671387061328,
      -308063236482073023103224000, 77571447573499248151475601408,
      -7518849546538508344706468298240, -13868818821843824930656553164800,
      54477259405062193366605126863520768, -2040157244540177930109894227347341312,
      -154700620968536476594817568546083696640, 5605483541855189382932690984345275465728,
      248272703488870629829428477789655655251968],
    poly [-32768, 114487808, -179324125248, 163630950776600, -94206124523097179,
      34071132494910709584, -6739132750312186793808, 106236951558962993035344,
      308690728141579623647070912, -77687830235978839611668399616,
      7488860756061557213862603996672, 22053356754995186183852219123712,
      -55435735200376656656929290214278144, 2192599134238950790003299734372044800,
      147667270671246819787009511174476296192, -6301780533494504043823620647412323844096,
      -248272703488870629829428477789655655251968],
    poly [3096576, -7960425984, 8518248676224, -4500571993919064, 802344835071508680,
      413874408840990869520, -321854470125554680216560, 106502941333887153798895488,
      -22739984195623055911710953856, 3535425223239985414940564619264,
      -348215314992171289258891926564864, 7603545953152692202315011499293696,
      1775782874593824897714316287003463680, -77843069577658667137206256694697517056,
      -4168084538037225989704082952964875485184, 0],
    poly [180182016, -457934964480, 480346971367536, -241026947495022024, 30384695768145360264,
      30921718902464072416608, -19161471171154819775812992, 5068372786591254350184394560,
      -693339634673104842284000251392, 47959234049007408167819362902528,
      -1845989764265335510565148232654848, 21607912716145458797466542012645376,
      15788203620027872955149029115879534592, -977293291745619257496742461448949465088,
      -50496108082022558746089474113405573922816]]
  apply with_seed (A := A) (e := 248272703488870629829428477789655655251968)
    (j := 847288609443) (by decide) (by decide) hs
  · intro v; simp [A, poly, List.foldl]; ring
  · refine ⟨?_, ?_, ?_⟩ <;> simp [A, poly, List.foldl]
  · intro i; rw [hv]; fin_cases i <;> simp [A, poly, List.foldl] <;> ring_nf <;> omega
  · rw [hv]; simp [A, poly, List.foldl]; ring_nf; omega

set_option maxHeartbeats 2000000 in
theorem cover : ∀ i : Fin 243,
    i.val % 9 ≠ 0 → i.val % 9 ≠ 4 → i.val % 9 ≠ 5 →
    ∃ a : Fin 27, let s : ℤ := (a.val : ℤ) - 13
      ¬3 ∣ s ∧
      ((i.val : ℤ) * s ^ 3 ≡ 1 [ZMOD 27] ∨ (i.val : ℤ) * s ^ 3 ≡ 2 [ZMOD 9] ∨
       (i.val : ℤ) * s ^ 3 ≡ 3 [ZMOD 243] ∨ (i.val : ℤ) * s ^ 3 ≡ 6 [ZMOD 81] ∨
       (i.val : ℤ) * s ^ 3 ≡ 12 [ZMOD 81]) := by decide +kernel

theorem choose_seed (n : ℤ) (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (h9 : n % 9 ≠ 0) :
    ∃ s : ℤ, ¬3 ∣ s ∧
      (n * s ^ 3 ≡ 1 [ZMOD 27] ∨ n * s ^ 3 ≡ 2 [ZMOD 9] ∨
       n * s ^ 3 ≡ 3 [ZMOD 243] ∨ n * s ^ 3 ≡ 6 [ZMOD 81] ∨
       n * s ^ 3 ≡ 12 [ZMOD 81]) := by
  let i : Fin 243 := ⟨(n % 243).toNat, by omega⟩
  have hi : (i.val : ℤ) = n % 243 := by dsimp [i]; omega
  have hni : n ≡ (i.val : ℤ) [ZMOD 243] := hi ▸ (Int.mod_modEq n 243).symm
  have hm := hni.of_dvd (show (9 : ℤ) ∣ 243 by decide)
  have hr : (i.val % 9 : ℤ) = n % 9 := hm.symm
  have h4 : n % 9 ≠ 4 := fun h => hn (.inl h)
  have h5 : n % 9 ≠ 5 := fun h => hn (.inr h)
  obtain ⟨a, hs, h⟩ := cover i (by omega) (by omega) (by omega)
  let s : ℤ := (a.val : ℤ) - 13
  have hn' := hni.mul_right (s ^ 3)
  refine ⟨s, hs, ?_⟩
  rcases h with h | h | h | h | h
  · exact .inl ((hn'.of_dvd (by decide)).trans h)
  · exact .inr (.inl ((hn'.of_dvd (by decide)).trans h))
  · exact .inr (.inr (.inl (hn'.trans h)))
  · exact .inr (.inr (.inr (.inl ((hn'.of_dvd (by decide)).trans h))))
  · exact .inr (.inr (.inr (.inr ((hn'.of_dvd (by decide)).trans h))))

theorem seed_path (n : ℤ) (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (h9 : n % 9 ≠ 0) :
    ∃ (F : Fin 4 → ℤ[X]) (P : Fin 4 → ℤ) (e₀ a₀ : ℤ), e₀ ≠ 0 ∧ a₀ ≠ 0 ∧
      (∀ t : ℤ, (F 0).eval t ^ 3 + (F 1).eval t ^ 3 + (F 2).eval t ^ 3 = n * (F 3).eval t ^ 3) ∧
      (F 0).eval 0 = e₀ ∧ (F 1).eval 0 = -e₀ ∧ (F 2).eval 0 = 0 ∧ (F 3).eval 0 = 0 ∧
      (∀ i : Fin 4, (F i).eval 1 = a₀ * P i) ∧ IsCoprime (3 : ℤ) (P 3) ∧ P 3 ≠ 0 := by
  obtain ⟨s, hs, h⟩ := choose_seed n hn h9
  rcases h with h | h | h | h | h
  · exact access1 hs h
  · exact access2 hs h
  · exact access3 hs h
  · exact access6 hs h
  · exact access12 hs h

theorem richmond_path (n : ℤ) (m : ℕ) (hm : 0 < m) (h3 : IsCoprime 3 (m : ℤ)) :
    ∃ (F : Fin 4 → ℤ[X]) (Q : Fin 4 → ℤ) (f b : ℤ), f ≠ 0 ∧ b ≠ 0 ∧
      (∀ t : ℤ, (F 0).eval t ^ 3 + (F 1).eval t ^ 3 + (F 2).eval t ^ 3 = n * (F 3).eval t ^ 3) ∧
      (F 0).eval 0 = f ∧ (F 1).eval 0 = -f ∧ (F 2).eval 0 = 0 ∧ (F 3).eval 0 = 0 ∧
      (∀ i : Fin 4, (F i).eval 1 = b * Q i) ∧ IsCoprime (m : ℤ) (Q 3) ∧ Q 3 ≠ 0 := by
  obtain ⟨s, hspos, hcop⟩ := choose_parameter (3 * n) m hm
  have hs : s ≠ 0 := by rintro rfl; simp at hspos
  let K : ℤ[X] := C (3 * n) * X ^ 3
  let H : ℤ[X] := C (s ^ 6) - K * C (s ^ 3) + K ^ 2
  let F : Fin 4 → ℤ[X] := ![(C (s ^ 3) + K) * H, 3 * K * C (s ^ 6) - C (s ^ 9) - K ^ 3,
    3 * K * C (s ^ 3) * (C (s ^ 3) - K), C 3 * X * C (s ^ 2) * H]
  refine ⟨F, fun i => (F i).eval 1, s ^ 9, 1, pow_ne_zero _ hs, one_ne_zero,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; simp [F, H, K]; ring
  · simp [F, H, K]; ring
  · simp [F, H, K]
  · simp [F, H, K]
  · simp [F, H, K]
  · intro i; simp
  · convert h3.symm.mul_right hcop using 1
    simp [F, H, K]; ring
  · dsimp only
    have he : (F 3).eval 1 = 3 * (s ^ 2 * (s ^ 6 - 3 * n * s ^ 3 + (3 * n) ^ 2)) := by
      simp [F, H, K]; ring
    rw [he]; positivity

theorem finite_avoid (n : ℤ) (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (m : ℕ) (hm : 0 < m) :
    ∃ D : ℤ, 0 < D ∧ IsCoprime (m : ℤ) D ∧ IsSumOfThreeCubes (D ^ 3 * n) := by
  by_cases h9 : n % 9 = 0
  · have h := avoid_nine (n / 9) m hm
    rwa [show 9 * (n / 9) = n by omega] at h
  have hA := seed_path n hn h9
  obtain ⟨k, b, hb, hmb⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 3 (by decide)
  have hbpos : 0 < b := by by_contra! hz; simp [show b = 0 by omega] at hmb; omega
  have h3b : IsCoprime (3 : ℤ) (b : ℤ) :=
    (show Prime (3 : ℤ) by norm_num).coprime_iff_not_dvd.2 (by exact_mod_cast hb)
  obtain ⟨D, hD, hr⟩ := combine_paths h3b hA (richmond_path n b hbpos h3b)
  have h3 := hD.of_mul_left_left
  have hnD : D ≠ 0 := by
    have := (show Prime (3 : ℤ) by norm_num).coprime_iff_not_dvd.1 h3
    rintro rfl; exact this (dvd_zero _)
  have hmD : IsCoprime (m : ℤ) D := by
    rw [hmb]; push_cast
    exact h3.pow_left.mul_left hD.of_mul_left_right
  by_cases hp : 0 < D
  · exact ⟨D, hp, hmD, hr⟩
  · obtain ⟨x, y, z, he⟩ := hr
    refine ⟨-D, by omega, ?_, -x, -y, -z, ?_⟩
    · obtain ⟨u, v, huv⟩ := hmD
      exact ⟨u, -v, by linear_combination huv⟩
    · linear_combination -he

theorem clear_good_factors {B₁ B₂ : ℕ}
    (h1 : ∀ (p e : ℕ) (m : ℤ), p.Prime → B₁ < p → p % 3 = 1 → ¬(p : ℤ) ∣ m →
      IsSumOfThreeCubes ((p : ℤ) ^ (3 * e) * m) → IsSumOfThreeCubes m)
    (h2 : ∀ (p e : ℕ) (m : ℤ), p.Prime → B₂ < p → p % 3 = 2 → ¬(p : ℤ) ∣ m →
      IsSumOfThreeCubes ((p : ℤ) ^ (3 * e) * m) → IsSumOfThreeCubes m)
    (n : ℤ) (d : ℕ) (hd : 0 < d)
    (hgood : ∀ p : ℕ, p.Prime → p ∣ d → max (max B₁ B₂) 3 < p ∧ ¬(p : ℤ) ∣ n)
    (hrep : IsSumOfThreeCubes ((d : ℤ) ^ 3 * n)) : IsSumOfThreeCubes n := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h1d : d = 1
    · simpa [h1d] using hrep
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime h1d
    have hpd : p ∣ d := Nat.minFac_dvd d
    obtain ⟨hB, hndn⟩ := hgood p hp hpd
    obtain ⟨e, q, hndq, hd_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p hp.ne_one
    have he_pos : 0 < e := by
      by_contra h0
      have he0 : e = 0 := by omega
      rw [he0, pow_zero, one_mul] at hd_eq
      exact hndq (hd_eq ▸ hpd)
    have hq_pos : 0 < q := by
      by_contra! hq0
      have : q = 0 := by omega
      rw [this, mul_zero] at hd_eq
      omega
    have hq_lt : q < d := by
      rw [hd_eq]
      exact lt_mul_of_one_lt_left hq_pos (one_lt_pow₀ hp.one_lt he_pos.ne')
    have hnd_target : ¬(p : ℤ) ∣ (q : ℤ) ^ 3 * n := by
      have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      intro hdvd
      rcases hpZ.dvd_mul.mp hdvd with hq3 | hn_dvd
      · have hqZ : (p : ℤ) ∣ (q : ℤ) := hpZ.dvd_of_dvd_pow hq3
        exact hndq (by exact_mod_cast hqZ)
      · exact hndn hn_dvd
    have hrep' : IsSumOfThreeCubes ((p : ℤ) ^ (3 * e) * ((q : ℤ) ^ 3 * n)) := by
      convert hrep using 1
      rw [hd_eq]; push_cast; rw [mul_pow, ← pow_mul, mul_comm e 3]; ring
    have hq_rep : IsSumOfThreeCubes ((q : ℤ) ^ 3 * n) := by
      have hp3 : p ≠ 3 := by omega
      have hnd3 : ¬3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
      by_cases hmod : p % 3 = 1
      · exact h1 p e ((q : ℤ) ^ 3 * n) hp (by omega) hmod hnd_target hrep'
      · exact h2 p e ((q : ℤ) ^ 3 * n) hp (by omega) (by omega) hnd_target hrep'
    exact ih q hq_lt hq_pos
      (fun l hl hld => hgood l hl (hd_eq ▸ dvd_mul_of_dvd_right hld _)) hq_rep

theorem main : H1 → H2 → type_of% @SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9 := by
  rintro ⟨B₁, h1⟩ ⟨B₂, h2⟩ n
  refine ⟨mod_9_of_isSumOfThreeCubes n, fun hn => ?_⟩
  by_cases hz : n = 0
  · subst hz; exact ⟨0, 0, 0, by norm_num⟩
  let B : ℕ := max (max B₁ B₂) 3
  let M : ℕ := B.factorial * n.natAbs
  have hM : 0 < M := Nat.mul_pos (Nat.factorial_pos B) (Int.natAbs_pos.mpr hz)
  obtain ⟨D, hDpos, hcop, hrep⟩ := finite_avoid n hn M hM
  let d : ℕ := D.toNat
  have hd_pos : 0 < d := by dsimp [d]; omega
  have hd_cast : (d : ℤ) = D := Int.toNat_of_nonneg hDpos.le
  have hcop_nat : M.Coprime d := by
    have h := Int.isCoprime_iff_gcd_eq_one.mp hcop
    rw [Int.gcd_def, Int.natAbs_natCast, ← hd_cast, Int.natAbs_natCast] at h
    exact h
  apply clear_good_factors h1 h2 n d hd_pos _ (hd_cast.symm ▸ hrep)
  intro p hp hpd
  have hp_not_M : ¬p ∣ M := fun h => hp.not_dvd_one (hcop_nat ▸ Nat.dvd_gcd h hpd)
  constructor
  · by_contra hle
    exact hp_not_M (dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos (by omega)) _)
  · intro hpn
    exact hp_not_M (dvd_mul_of_dvd_right (Int.natCast_dvd.mp hpn) _)

end OMA.R_SumOfThreeCubes_isSumOfThreeCubes_iff_mod_9_R3
