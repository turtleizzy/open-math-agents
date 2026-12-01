import TwoPrimesInEveryClass
import UnboundedCounts

/-! # Unbounded A399669 counts in every arithmetic progression of indices -/

namespace A399669
open Filter

/-- Inject the ordered prime-pair construction into any specified family of integer witnesses. -/
theorem pairs_le_witness_mass {m a X B : ℕ} (witnesses : ℕ → Finset ℕ) (P Q : Finset ℕ)
    (hP : ∀ p∈P, 2*B+2*a+4 < p ∧ p ≤ X) (hQ : ∀ q∈Q, q ≤ X)
    (hclass : ∀ p∈P, ∀ q∈Q, p+q ≡ 2*a+2 [MOD 2*m])
    (hmem : ∀ p∈P, ∀ q∈Q, ∀ n, 2*n+2=p+q → p∈witnesses n) :
    P.card*Q.card ≤ ∑ n∈((Finset.range (X+1)).filter fun n => B<n ∧ n ≡ a [MOD m]),
      (witnesses n).card := by
  classical
  let I := (Finset.range (X + 1)).filter fun n => B < n ∧ n ≡ a [MOD m]
  let F : ℕ × ℕ → Σ _ : ℕ, ℕ := fun (p,q) => ⟨(p + q - 2)/2,p⟩
  have bounds {p q : ℕ} (hp : p ∈ P) (hq : q ∈ Q) :
      2 * ((p + q - 2)/2) + 2 = p + q ∧ (p + q - 2)/2 ≡ a [MOD m] := by
    have hp' := (hP p hp).1
    have h := (hclass p hp q hq).symm
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 2 * a + 2 ≤ p + q)).mp h
    have heq : p + q = 2 * (a + m * t) + 2 := by rw [ht]; ring
    have hindex : (p + q - 2)/2 = a + m * t := by omega
    exact ⟨by omega, by simp [hindex, Nat.ModEq, Nat.add_mod]⟩
  have hmap : Set.MapsTo F ((P ×ˢ Q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (I.sigma witnesses) := by
    rintro ⟨p,q⟩ hpq
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
    obtain ⟨heq,ha⟩ := bounds hp hq
    obtain ⟨hpB,hpX⟩ := hP p hp
    have hqX := hQ q hq
    let n := (p + q - 2)/2
    change 2 * n + 2 = p + q at heq
    change (⟨n,p⟩ : Σ _ : ℕ, ℕ) ∈ I.sigma witnesses
    have hi : n∈I := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),by omega,ha⟩
    exact Finset.mem_sigma.2 ⟨hi,hmem p hp q hq n heq⟩
  have hinj : ((P ×ˢ Q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).InjOn F := by
    rintro ⟨p,q⟩ ha ⟨p',q'⟩ hb hab
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp ha
    obtain ⟨hp',hq'⟩ := Finset.mem_product.mp hb
    have h := (bounds hp hq).1
    have h' := (bounds hp' hq').1
    have h1 : (p + q - 2)/2 = (p'+q'-2)/2 := congrArg Sigma.fst hab
    have h2 : p = p' := congrArg (fun t : Σ _ : ℕ, ℕ => t.2) hab
    congr 1; omega
  calc
    P.card * Q.card = (P ×ˢ Q).card := by simp
    _ ≤ (I.sigma witnesses).card := Finset.card_le_card_of_injOn F hmap hinj
    _ = ∑ n ∈ I, (witnesses n).card := Finset.card_sigma _ _

/-- A class with two units adding to the prescribed even residue supplies ordered
prime pairs. Its first coordinate can be recovered as a witness at the pair's index. -/
theorem prime_pairs_le_mass {m a X B : ℕ} (P Q : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 * B + 2 * a + 4 < p ∧ p ≤ X)
    (hQ : ∀ q ∈ Q, q.Prime ∧ 2 < q ∧ ¬(q - 2).Prime ∧ q ≤ X)
    (hclass : ∀ p ∈ P, ∀ q ∈ Q, p + q ≡ 2 * a + 2 [MOD 2 * m]) :
    P.card * Q.card ≤ ∑ n ∈ ((Finset.range (X + 1)).filter fun n => B < n ∧ n ≡ a [MOD m]),
      (counts n).card := by
  apply pairs_le_witness_mass counts P Q (fun p hp => (hP p hp).2) (fun q hq => (hQ q hq).2.2.2) hclass
  intro p hp q hq n he
  obtain ⟨hpP,_,_⟩ := hP p hp
  obtain ⟨hqP,hq2,hqc,_⟩ := hQ q hq
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),hpP,
    by rwa [show 2*n-p=q-2 by omega],by rwa [show 2*n+2-p=q by omega]⟩

private theorem bounded_pairs {m a X B K : ℕ} (P Q : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 * B + 2 * a + 4 < p ∧ p ≤ X)
    (hQ : ∀ q ∈ Q, q.Prime ∧ 2 < q ∧ ¬(q - 2).Prime ∧ q ≤ X)
    (hclass : ∀ p ∈ P, ∀ q ∈ Q, p + q ≡ 2 * a + 2 [MOD 2 * m])
    (hbad : ∀ n > B, n ≤ X → n ≡ a [MOD m] → (counts n).card ≤ K) :
    P.card * Q.card ≤ (X + 1) * K := by
  classical
  let I := (Finset.range (X + 1)).filter fun n => B < n ∧ n ≡ a [MOD m]
  calc
    P.card * Q.card ≤ ∑ n ∈ I, (counts n).card := prime_pairs_le_mass P Q hP hQ hclass
    _ ≤ ∑ _n ∈ I, K := Finset.sum_le_sum fun n hn =>
      hbad n (Finset.mem_filter.mp hn).2.1 (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hn).1))
        (Finset.mem_filter.mp hn).2.2
    _ = I.card * K := by simp
    _ ≤ (X + 1) * K := by
      apply Nat.mul_le_mul_right
      simpa [I] using Finset.card_filter_le (Finset.range (X + 1)) (fun n => B < n ∧ n ≡ a [MOD m])

def primes_through (m a C X : ℕ) := (Finset.range (X + 1)).filter
  (fun p : ℕ => p.Prime ∧ p ≡ a [MOD m] ∧ C < p)

/-- Lower bounds on primes in two reduced residue classes yield large counts
in each prescribed progression whenever the indicated powers of U and V separate. -/
theorem power_every_class_of_prime_growth (s t U V : ℕ) (ht0 : 0<t)
    (hU : 2≤U) (hV : 2≤V) (gap : V^(t+s)<U^(2*t))
    (growth : ∀ m a C : ℕ, 0 < m → a.Coprime m → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k : ℕ in atTop, c * (U:ℝ)^k ≤ ((primes_through m a C (V^k)).card : ℝ))
    (m a B : ℕ) (hm : 0 < m) : ∃ n > B, n ≡ a [MOD m] ∧ n^s < (counts n).card^t := by
  by_contra! hbad
  let M := 2 * m
  have hM : 0 < M := by dsimp [M]; omega
  obtain ⟨x,y,hx,hy,hxy⟩ := even_unit_sum m a hm
  obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes (M + 3)
  have hc : M.Coprime r := (hrp.coprime_iff_not_dvd.mpr (by
    intro hd; have := Nat.le_of_dvd hM hd; omega)).symm
  let z := Nat.chineseRemainder hc y 2
  have hc2 : (2 : ℕ).Coprime r := (hrp.coprime_iff_not_dvd.mpr (by
    intro hd; have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega)).symm
  have hu : (z : ℕ).Coprime (M * r) := Nat.coprime_mul_iff_right.mpr
    ⟨z.property.1.gcd_eq.trans hy, z.property.2.gcd_eq.trans hc2⟩
  obtain ⟨c,hcpos,hc'⟩ := growth M x (2 * B + 2 * a + 4) hM hx
  obtain ⟨d,hdpos,hd'⟩ := growth (M * r) z (r + 2) (Nat.mul_pos hM hrp.pos) hu
  let lo : ℝ := (U:ℝ)^(2*t)
  let hi : ℝ := (V:ℝ)^(t+s)
  have hupos : (0:ℝ)<U := by exact_mod_cast (by omega : 0<U)
  have hvone : (1:ℝ)≤V := by exact_mod_cast (by omega : 1≤V)
  have hvpos : (0:ℝ)<V := by linarith
  have hhipos : 0<hi := by dsimp [hi]; positivity
  have hlg : hi<lo := by dsimp [hi,lo]; exact_mod_cast gap
  have hbig : ∀ᶠ j : ℕ in atTop, 2/(c*d)<(lo/hi)^j :=
    (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hhipos).mpr hlg)).eventually_gt_atTop _
  have ht : Tendsto (fun j : ℕ => t*j) atTop atTop :=
    tendsto_atTop_mono (fun j => by simpa using Nat.mul_le_mul_right j ht0) tendsto_id
  obtain ⟨j,hcL,hdL,hL⟩ := ((ht.eventually hc').and ((ht.eventually hd').and hbig)).exists
  let k := t*j
  have hbound (n : ℕ) (hn : B<n) (hnX : n≤V^k) (hna : n ≡ a [MOD m]) :
      (counts n).card ≤ V^(s*j) := by
    apply (Nat.pow_le_pow_iff_left ht0.ne').mp
    calc
      _ ≤ n^s := hbad n hn hna
      _ ≤ (V^k)^s := Nat.pow_le_pow_left hnX _
      _ = (V^(s*j))^t := by simp only [k,← pow_mul]; congr 1; ring
  let P := primes_through M x (2 * B + 2 * a + 4) (V^k)
  let Q := primes_through (M * r) z (r + 2) (V^k)
  have hPm (p : ℕ) (hp : p∈P) : p ≤ V^k ∧ p.Prime ∧ p ≡ x [MOD M] ∧ 2 * B + 2 * a + 4 < p := by
    simpa [P,primes_through,Nat.lt_succ_iff] using hp
  have hQm (q : ℕ) (hq : q∈Q) : q ≤ V^k ∧ q.Prime ∧ q ≡ z [MOD M * r] ∧ r + 2 < q := by
    simpa [Q,primes_through,Nat.lt_succ_iff] using hq
  have hqcond (q : ℕ) (hq : q∈Q) : q.Prime ∧ 2 < q ∧ ¬ (q - 2).Prime ∧ q ≤ V^k := by
    obtain ⟨hqX,hqP,hqz,hqr⟩ := hQm q hq
    have hmod := (hqz.of_dvd (dvd_mul_left r M)).trans z.property.2
    have hdvd := (Nat.modEq_iff_dvd' (by omega : 2 ≤ q)).mp hmod.symm
    refine ⟨hqP,by omega,?_,hqX⟩
    intro hpr
    rcases hpr.eq_one_or_self_of_dvd r hdvd with hh|hh <;> omega
  have hcard := bounded_pairs P Q (fun p hp => ⟨(hPm p hp).2.1,(hPm p hp).2.2.2,(hPm p hp).1⟩)
    hqcond (fun p hp q hq => ((hPm p hp).2.2.1.add
      (((hQm q hq).2.2.1.of_dvd (dvd_mul_right M r)).trans z.property.1)).trans hxy) hbound
  change c * (U:ℝ)^k ≤ (P.card : ℝ) at hcL
  change d * (U:ℝ)^k ≤ (Q.card : ℝ) at hdL
  have hmul := mul_le_mul hcL hdL (by positivity) (by positivity)
  have hcard' : (P.card : ℝ) * Q.card ≤ ((V:ℝ)^k+1)*(V:ℝ)^(s*j) := by exact_mod_cast hcard
  have h1 : (1:ℝ)≤(V:ℝ)^k := one_le_pow₀ hvone
  have hpow : (0:ℝ)≤(V:ℝ)^(s*j) := by positivity
  have hupper : (P.card : ℝ)*Q.card ≤ 2*hi^j := calc
    _ ≤ ((V:ℝ)^k+1)*(V:ℝ)^(s*j) := hcard'
    _ ≤ 2*((V:ℝ)^k*(V:ℝ)^(s*j)) := by nlinarith only [mul_le_mul_of_nonneg_right h1 hpow]
    _ = _ := by dsimp [hi,k]; rw [← pow_add,← pow_mul,add_mul]
  have hsame : lo^j = (U:ℝ)^k*(U:ℝ)^k := by
    dsimp [lo,k]
    rw [← pow_add, ← pow_mul]
    congr 1
    ring
  have hlower : (c*d)*lo^j ≤ (P.card : ℝ)*Q.card := calc
    _ = (c*(U:ℝ)^k)*(d*(U:ℝ)^k) := by rw [hsame]; ring
    _ ≤ _ := hmul
  have hh := (div_lt_iff₀ (mul_pos hcpos hdpos)).mp hL
  rw [div_pow] at hh
  have hpos : 0<hi^j := by positivity
  field_simp [hpos.ne'] at hh
  nlinarith only [hh, hlower, hupper]

/-- Two classes each supply order `2^k` prime choices through `3^k`. At scales `k=4*j`,
their product grows faster than `(3^k+1) * 3^j`, yielding more than the fourth root
of the index in counted primes arbitrarily far out in the prescribed residue class. -/
theorem fourth_power_every_class_of_prime_growth
    (growth : ∀ m a C : ℕ, 0 < m → a.Coprime m → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k : ℕ in atTop, c * 2^k ≤ ((primes_through m a C (3^k)).card : ℝ))
    (m a B : ℕ) (hm : 0 < m) : ∃ n > B, n ≡ a [MOD m] ∧ n < (counts n).card ^ 4 := by
  simpa using power_every_class_of_prime_growth 1 4 2 3 (by decide) (by decide) (by decide)
    (by decide) growth m a B hm

theorem unbounded_every_class_of_prime_growth
    (growth : ∀ m a C : ℕ, 0 < m → a.Coprime m → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k : ℕ in atTop, c * 2^k ≤ ((primes_through m a C (3^k)).card : ℝ))
    (m a B K : ℕ) (hm : 0 < m) : ∃ n > B, n ≡ a [MOD m] ∧ K < (counts n).card := by
  obtain ⟨n, hn, hclass, hcount⟩ := fourth_power_every_class_of_prime_growth growth m a (B + K^4) hm
  refine ⟨n, by omega, hclass, ?_⟩
  by_contra! hle
  have := Nat.pow_le_pow_left hle 4
  omega

end A399669
