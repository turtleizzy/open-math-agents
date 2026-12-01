import GapPrimeSieveLocal
import EnergySieveBound
import ShiftedPrimeSieve

/-! A uniform Selberg upper bound for primes separated by a positive gap.
The sieve omits primes dividing twice the gap. -/
namespace A399669.Gap
open Finset MathlibNt.SieveTheory.LiuWeight

def wheelPrimes (h Y : ℕ) := Y.primesLE.filter fun p => ¬p∣2*h

def wheel (h Y : ℕ) := ∏p∈wheelPrimes h Y,p

theorem wheelPrimes_eq_sdiff {h : ℕ} (hh : 0<h) (Y : ℕ) :
    wheelPrimes h Y = Y.primesLE \ (2*h).primeFactors := by
  ext p
  have h2 : 2*h≠0 := by omega
  simp only [wheelPrimes,mem_filter,mem_sdiff,Nat.mem_primeFactors]
  have : p∈Y.primesLE → p.Prime := fun hp => (Nat.mem_primesLE.1 hp).2
  tauto

theorem wheel_dvd (h Y : ℕ) : wheel h Y ∣ primorial Y := by
  rw [primorial_eq_prod_primesLE]
  exact prod_dvd_prod_of_subset _ _ _ (filter_subset ..)

theorem wheel_squarefree (h Y : ℕ) : Squarefree (wheel h Y) :=
  (squarefree_primorial Y).squarefree_of_dvd (wheel_dvd h Y)

private theorem wheel_factors (h Y : ℕ) : (wheel h Y).primeFactors=wheelPrimes h Y :=
  Nat.primeFactors_prod (fun _ hp => (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2)

private theorem mem_wheel {p h Y : ℕ} (hp : p.Prime) (hd : p∣wheel h Y) :
    p∈wheelPrimes h Y := by
  rw [←wheel_factors]
  exact Nat.mem_primeFactors.2 ⟨hp,hd,(wheel_squarefree h Y).ne_zero⟩

private theorem good_prime {p h Y : ℕ} (hp : p∈wheelPrimes h Y) : p.Prime ∧ 2<p ∧ ¬p∣h := by
  obtain ⟨hP,he⟩ := mem_filter.1 hp
  have hprime := (Nat.mem_primesLE.1 hP).2
  have hn : p≠2 := by rintro rfl;exact he (dvd_mul_right ..)
  exact ⟨hprime,lt_of_le_of_ne hprime.two_le hn.symm,fun hh => he (hh.trans (dvd_mul_left ..))⟩

noncomputable def sieve (h N Y : ℕ) : BoundingSieve where
  support := (range N).image (code h)
  prodPrimes := wheel h Y
  prodPrimes_squarefree := wheel_squarefree h Y
  weights v := ((range N).filter fun n => code h n=v).card
  weights_nonneg _ := by positivity
  totalMass := N
  nu := rho h
  nu_mult := rho_mul h
  nu_pos_of_prime p hp hd := by
    have hg := good_prime (mem_wheel hp hd)
    rw [rho_prime hp hg.2.2]
    exact div_pos (by norm_num) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime p hp hd := by
    have hg := good_prime (mem_wheel hp hd)
    rw [rho_prime hp hg.2.2,div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast hg.2.1

private lemma fiber_count (h N : ℕ) (F : ℕ → Prop) [DecidablePred F] :
    (∑ c∈(range N).image (code h),if F c then ((range N).filter fun n => code h n=c).card else 0)=
      ((range N).filter fun n => F (code h n)).card := by
  rw [←sum_filter,Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext n
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_image_of_mem _ h.1,h.2⟩⟩

theorem sieve_rem (h N Y d : ℕ) (hd : d∣wheel h Y) : |(sieve h N Y).rem d| ≤ d := by
  let : NeZero d := ⟨fun e => (wheel_squarefree h Y).ne_zero (by simpa [e] using hd)⟩
  have hs : (sieve h N Y).multSum d=(((range N).filter fun n => d ∣ code h n).card:ℝ) := by
    unfold BoundingSieve.multSum
    change (∑ c∈(range N).image (code h),if d∣c then (((range N).filter fun n => code h n=c).card:ℝ) else 0)=_
    rw [←fiber_count h N (fun c => d∣c)]
    push_cast
    rfl
  unfold BoundingSieve.rem
  rw [hs]
  exact interval_error h N d

theorem sieve_sifted (h N Y : ℕ) : (sieve h N Y).siftedSum =
    (((range N).filter fun n => (wheel h Y).Coprime (code h n)).card:ℝ) := by
  unfold BoundingSieve.siftedSum
  change (∑ c∈(range N).image (code h),if (wheel h Y).Coprime c then (((range N).filter fun n => code h n=c).card:ℝ) else 0)=_
  rw [←fiber_count h N (fun c => (wheel h Y).Coprime c)]
  push_cast
  rfl

theorem two_le_prime_term (h N Y p : ℕ) (hp : p∈wheelPrimes h Y) :
    2/(p:ℝ) ≤ (sieve h N Y).selbergTerms p := by
  obtain ⟨hP,hl,hd⟩ := good_prime hp
  rw [BoundingSieve.selbergTerms_apply,hP.primeFactors,prod_singleton]
  change 2/(p:ℝ) ≤ rho h p*(1-rho h p)⁻¹
  rw [rho_prime hP hd,←div_eq_mul_inv]
  have hp0 : (0:ℝ)<p := by exact_mod_cast hP.pos
  have hl' : (2:ℝ)<p := by exact_mod_cast hl
  have h1 : 0<1-2/(p:ℝ) := sub_pos.2 ((div_lt_one hp0).2 hl')
  rw [le_div_iff₀ h1]
  nlinarith [sq_nonneg (2/(p:ℝ))]

private lemma large_prime {h Y p : ℕ} (hp : p.Prime) (hl : Y<p) :
    (wheel h Y).Coprime p := by
  apply (hp.coprime_iff_not_dvd.2 ?_).symm
  intro hh
  exact hl.not_ge (Nat.mem_primesLE.1 (mem_filter.1 (mem_wheel hp hh)).1).1

/-- Only the smaller prime can force exclusion from the sifted sum when both
forms are prime. The smaller prime then lies in the interval [0,Y]. -/
theorem shifted_le_sifted {h : ℕ} (hh : 0<h) (X Y : ℕ) :
    ((A399669.shiftedPrimePairs h X).card:ℝ) ≤ (sieve h X Y).siftedSum+(Y+1:ℝ) := by
  let K := (range X).filter fun n => (wheel h Y).Coprime (code h n)
  have hi : (A399669.shiftedPrimePairs h X).card ≤ (K∪range (Y+1)).card := by
    apply Finset.card_le_card_of_injOn (fun q => q-h)
    · intro q hq
      change q-h∈K∪range (Y+1)
      obtain ⟨hqS,ht⟩ := mem_filter.1 hq
      obtain ⟨hX,hp⟩ := Nat.mem_primesLE.1 hqS
      have ht0 := ht.pos
      have he : q-h+h=q := by omega
      by_cases hy : q-h≤Y
      · exact mem_union_right _ (mem_range.2 (by omega))
      · apply mem_union_left
        apply mem_filter.2 ⟨mem_range.2 (by omega),?_⟩
        unfold code
        rw [he]
        exact (large_prime ht (by omega)).mul_right (large_prime hp (by omega))
    · intro q hq q' hq' e
      have ht := (mem_filter.1 hq).2.pos
      have ht' := (mem_filter.1 hq').2.pos
      change q-h=q'-h at e
      omega
  rw [sieve_sifted]
  change ((A399669.shiftedPrimePairs h X).card:ℝ) ≤ (K.card:ℝ)+(Y+1)
  exact_mod_cast hi.trans ((card_union_le ..).trans_eq (by rw [card_range]))

/-- Uniform in the positive gap, the interval length, and both sieve cutoffs. -/
theorem shifted_selberg {h : ℕ} (hh : 0<h) (X Y R : ℕ) (hR : 1≤R) :
    ((A399669.shiftedPrimePairs h X).card:ℝ) ≤ (X:ℝ) /
      truncatedSelbergDenominator (sieve h X Y) R + ((R:ℝ)^2+1)^3*(R:ℝ)^2+(Y+1) := by
  have h := Energy.sifted_le (sieve h X Y) R hR (sq_nonneg (R:ℝ)) (fun d hd hle =>
    (sieve_rem h X Y d (Nat.mem_divisors.1 hd).1).trans (by exact_mod_cast hle))
  exact (shifted_le_sifted hh X Y).trans (add_le_add_left h _)

end A399669.Gap
#print axioms A399669.Gap.two_le_prime_term
#print axioms A399669.Gap.shifted_selberg
