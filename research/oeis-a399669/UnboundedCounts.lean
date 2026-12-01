import Mathlib
open Filter

namespace A399669

/-- The summands counted by A399669 at index `n`. -/
def counts (n : ℕ) : Finset ℕ := (Finset.range (2 * n)).filter fun p =>
  p.Prime ∧ ¬ (2 * n - p).Prime ∧ (2 * n + 2 - p).Prime

/-- The eligible primes in the residue class 5 modulo 6 up to `X`. -/
def eligible (X : ℕ) : Finset ℕ := (Finset.range (X+1)).filter fun p =>
  p.Prime ∧ p % 6 = 5 ∧ 5 < p

private theorem old_partner_composite {q : ℕ} (hr : q % 6 = 5) (hq : 5 < q) : ¬ (q-2).Prime := by
  intro h
  have hd : 3 ∣ q-2 := by omega
  rcases h.eq_one_or_self_of_dvd 3 hd with h | h <;> omega

/-- An ordered pair `(p,q)` is determined by its index `(p+q-2)/2` and its
first summand. Consequently, a uniform bound on witness counts bounds the
square of the number of eligible primes. -/
theorem pair_count_in_class {K : ℕ} (h : ∀ n, n % 3 = 1 → (counts n).card ≤ K) (X : ℕ) :
    (eligible X).card ^ 2 ≤ (X + 1) * K := by
  classical
  let S := eligible X
  let I := (Finset.range (X+1)).filter (fun n => n % 3 = 1)
  let F : ℕ × ℕ → Σ _ : ℕ, ℕ := fun (p,q) => ⟨(p+q-2)/2,p⟩
  have hmem {x : ℕ} (hx : x ∈ S) : x ≤ X ∧ x.Prime ∧ x % 6 = 5 ∧ 5 < x := by
    simpa [S, eligible, Nat.lt_succ_iff] using hx
  have hmap : Set.MapsTo F ((S ×ˢ S : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (I.sigma counts) := by
    rintro ⟨p,q⟩ hpair
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpair
    obtain ⟨hpX, hpP, hpr, hp5⟩ := hmem hp
    obtain ⟨hqX, hqP, hqr, hq5⟩ := hmem hq
    let n := (p+q-2)/2
    have heq : 2*n+2 = p+q := by dsimp [n]; omega
    change (⟨n,p⟩ : Σ _ : ℕ, ℕ) ∈ I.sigma counts
    simp only [Finset.mem_sigma, I, Finset.mem_range, counts, Finset.mem_filter]
    exact ⟨⟨by omega, by omega⟩, by omega, hpP, by simpa [show 2*n-p=q-2 by omega] using old_partner_composite hqr hq5,
      by simpa [show 2*n+2-p=q by omega] using hqP⟩
  have hinj : ((S ×ˢ S : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).InjOn F := by
    rintro ⟨p,q⟩ ha ⟨p',q'⟩ hb hab
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp ha
    obtain ⟨hp',hq'⟩ := Finset.mem_product.mp hb
    have hpr := (hmem hp).2.2.1
    have hqr := (hmem hq).2.2.1
    have hpr' := (hmem hp').2.2.1
    have hqr' := (hmem hq').2.2.1
    have h1 : (p+q-2)/2 = (p'+q'-2)/2 := congrArg Sigma.fst hab
    have h2 : p = p' := congrArg (fun t : Σ _ : ℕ, ℕ => t.2) hab
    congr 1; omega
  calc
    (eligible X).card ^ 2 = (S ×ˢ S).card := by simp [pow_two, S]
    _ ≤ (I.sigma counts).card := Finset.card_le_card_of_injOn F hmap hinj
    _ = ∑ n ∈ I, (counts n).card := Finset.card_sigma _ _
    _ ≤ ∑ _n ∈ I, K := Finset.sum_le_sum (fun n hn => h n (Finset.mem_filter.mp hn).2)
    _ = I.card * K := by simp
    _ ≤ (X+1)*K := by
      apply Nat.mul_le_mul_right
      simpa [I] using (Finset.card_filter_le (Finset.range (X+1)) (fun n => n % 3 = 1))



private lemma summable_of_square_count {P : ℕ → Prop} [DecidablePred P]
    (hpos : ∀ n, P n → 0 < n) (K : ℕ)
    (hcount : ∀ X, ((Finset.range (X+1)).filter P).card ^ 2 ≤ (2*X+1)*K) :
    Summable ((Set.ofPred P).indicator (fun n : ℕ => Real.log n / n)) := by
  classical
  by_cases hinf : (Set.ofPred P).Infinite
  · let u := Nat.nth P
    have hbound (k : ℕ) : ((k:ℝ)+1)^2 ≤ (3*((K:ℝ)+1))*(u k) := by
      have t := hcount (u k)
      have ec := Nat.count_nth_succ_of_infinite hinf k
      rw [Nat.count_eq_card_filter_range] at ec
      rw [show (Nat.nth P k) = u k from rfl] at ec
      rw [ec] at t
      have hf : 0 < u k := hpos _ (Nat.nth_mem_of_infinite hinf _)
      exact_mod_cast (show (k+1)^2 ≤ 3*(K+1)*(u k) by nlinarith [Nat.mul_le_mul_right K (show 2*u k+1 ≤ 3*u k by omega)])
    let C := 3*((K:ℝ)+1)
    have hC : 0 < C := by dsimp [C]; positivity
    have U (k : ℕ) : Real.log (u k) / (u k) ≤ (4 * C ^ (3/4:ℝ)) * ((k:ℝ)+1) ^ (-(3/2):ℝ) := by
      let t : ℝ := u k
      have ht : 0 < t := by dsimp [t,u]; exact_mod_cast hpos _ (Nat.nth_mem_of_infinite hinf k)
      have hq : ((k:ℝ)+1)^2 / C ≤ t := (div_le_iff₀ hC).2 (by simpa [mul_comm, C,t] using hbound k)
      calc
        Real.log (u k) / (u k) ≤ (t^(1/4:ℝ)/(1/4))/t := div_le_div_of_nonneg_right (Real.log_le_rpow_div ht.le (by norm_num)) ht.le
        _ = 4*t^(-(3/4):ℝ) := by rw [show -(3/4:ℝ) = 1/4-1 by norm_num, Real.rpow_sub ht, Real.rpow_one]; ring
        _ ≤ 4*(((k:ℝ)+1)^2/C)^(-(3/4):ℝ) := by
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hq (by norm_num : -(3/4:ℝ) ≤ 0)) (by norm_num)
        _ = _ := by
          rw [Real.div_rpow (by positivity) hC.le, ← Real.rpow_natCast ((k:ℝ)+1) 2, ← Real.rpow_mul (by positivity), Real.rpow_neg hC.le]
          norm_num
          ring
    have hpserie : Summable (fun k : ℕ => ((k:ℝ)+1)^(-(3/2):ℝ)) := by
      simpa using ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ)< -1)))
    have H : Summable (fun k : ℕ => Real.log (u k) / (u k)) :=
      (hpserie.mul_left (4*C^(3/4:ℝ))).of_nonneg_of_le (fun k => div_nonneg (Real.log_nonneg (by exact_mod_cast hpos _ (Nat.nth_mem_of_infinite hinf k))) (by positivity)) U
    apply summable_subtype_iff_indicator.mp
    let e := @Nat.Subtype.orderIsoOfNat (Set.ofPred P) hinf.to_subtype
    apply e.toEquiv.summable_iff.mp
    change Summable (fun k : ℕ => Real.log ((e k : ℕ) : ℝ) / ((e k : ℕ) : ℝ))
    simpa only [u, Nat.nth_apply_eq_orderIsoOfNat hinf] using H
  · apply summable_of_hasFiniteSupport
    exact (Set.not_infinite.mp hinf).subset (Set.support_indicator_subset ..)

private lemma AP_not_square_bounded (K : ℕ) :
    ¬∀ X, ((Finset.range (X+1)).filter (fun p => p.Prime ∧ p%6=5 ∧ 5<p)).card^2 ≤ (2*X+1)*K := by
  intro hc
  have H := summable_of_square_count (P := fun p => p.Prime ∧ p%6=5 ∧ 5<p) (fun p h => h.1.pos) K hc
  apply ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div (a := (5 : ZMod 6)) (by decide)
  apply (summable_congr_atTop ?_).mp H
  filter_upwards [Filter.eventually_gt_atTop 5] with n hn
  have hmod : (n : ZMod 6) = 5 ↔ n%6=5 := ZMod.natCast_eq_natCast_iff' n 5 6
  by_cases hp : n.Prime <;> by_cases hm : n%6=5 <;>
    simp [Set.indicator, ArithmeticFunction.vonMangoldt.residueClass, hp, hm, hn,
      ArithmeticFunction.vonMangoldt_apply_prime, hmod]


/-- The sequence values are unbounded even along the progression 1,4,7,... . -/
theorem exists_many_counted_primes (K B : ℕ) :
    ∃ n > B, n % 3 = 1 ∧ K < (counts n).card := by
  have hu (L : ℕ) : ∃ n, n%3=1 ∧ L < (counts n).card := by
    by_contra! h
    apply AP_not_square_bounded L
    intro X
    exact (pair_count_in_class h X).trans (Nat.mul_le_mul_right L (by omega))
  obtain ⟨n, hn, hC⟩ := hu (2*B+K)
  have hcap : (counts n).card ≤ 2 * n := by
    simpa [counts] using (Finset.card_filter_le (Finset.range (2 * n))
      (fun p => p.Prime ∧ ¬ (2 * n - p).Prime ∧ (2 * n + 2 - p).Prime))
  exact ⟨n, by omega, hn, by omega⟩

end A399669
