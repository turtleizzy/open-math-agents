import TupleRootSieveLocal
import TuplePrimeCandidates
import EnergySieveBound

/-! A one-dimensional Selberg upper-bound sieve for prime distances to a
finite set of offsets. The exceptional primes are specified by their product. -/
namespace A399669.TupleSieve
open Finset MathlibNt.SieveTheory.LiuWeight

def primes (D Y : ℕ) := Y.primesLE.filter fun p => ¬p∣D

def wheel (D Y : ℕ) := ∏p∈primes D Y,p

def Good (T : Finset ℕ) (D Y : ℕ) : Prop := T.Nonempty ∧ ∀p∈primes D Y,
  T.card<p ∧ Set.InjOn (fun t : ℕ => (t:ZMod p)) T

theorem wheel_dvd (D Y : ℕ) : wheel D Y ∣ primorial Y := by
  rw [primorial_eq_prod_primesLE]
  exact prod_dvd_prod_of_subset _ _ _ (filter_subset ..)

theorem wheel_squarefree (D Y : ℕ) : Squarefree (wheel D Y) :=
  (squarefree_primorial Y).squarefree_of_dvd (wheel_dvd D Y)

theorem mem_wheel {p D Y : ℕ} (hp : p.Prime) (hd : p∣wheel D Y) : p∈primes D Y := by
  have he : (wheel D Y).primeFactors=primes D Y :=
    Nat.primeFactors_prod (fun _ h => (Nat.mem_primesLE.1 (mem_filter.1 h).1).2)
  rw [←he]
  exact Nat.mem_primeFactors.2 ⟨hp,hd,(wheel_squarefree D Y).ne_zero⟩

theorem rho_good_prime {T : Finset ℕ} {D Y p : ℕ} (hg : Good T D Y) (hp : p∈primes D Y) :
    rho T p=(T.card:ℝ)/p := by
  change (roots T p:ℝ)/p=_
  rw [roots_prime_injective T (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2 (hg.2 p hp).2]

noncomputable def sieve (T : Finset ℕ) (N D Y : ℕ) (hg : Good T D Y) : BoundingSieve where
  support := (range N).image (code T)
  prodPrimes := wheel D Y
  prodPrimes_squarefree := wheel_squarefree D Y
  weights v := ((range N).filter fun n => code T n=v).card
  weights_nonneg _ := by positivity
  totalMass := N
  nu := rho T
  nu_mult := rho_mul T
  nu_pos_of_prime p hp hd := by
    rw [rho_good_prime hg (mem_wheel hp hd)]
    exact div_pos (by exact_mod_cast Finset.card_pos.2 hg.1) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime p hp hd := by
    have h := mem_wheel hp hd
    rw [rho_good_prime hg h,div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast (hg.2 p h).1

private lemma fiber_count (T : Finset ℕ) (N : ℕ) (F : ℕ → Prop) [DecidablePred F] :
    (∑ c∈(range N).image (code T),if F c then ((range N).filter fun n => code T n=c).card else 0)=
      ((range N).filter fun n => F (code T n)).card := by
  rw [←sum_filter,Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext n
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_image_of_mem _ h.1,h.2⟩⟩

theorem sieve_rem (T : Finset ℕ) (N D Y d : ℕ) (hg : Good T D Y) (hd : d∣wheel D Y) :
    |(sieve T N D Y hg).rem d| ≤ d := by
  let : NeZero d := ⟨fun e => (wheel_squarefree D Y).ne_zero (by simpa [e] using hd)⟩
  have hs : (sieve T N D Y hg).multSum d=(((range N).filter fun n => d ∣ code T n).card:ℝ) := by
    unfold BoundingSieve.multSum
    change (∑ c∈(range N).image (code T),if d∣c then (((range N).filter fun n => code T n=c).card:ℝ) else 0)=_
    rw [←fiber_count T N (fun c => d∣c)]
    push_cast
    rfl
  unfold BoundingSieve.rem
  rw [hs]
  exact interval_error T N d

theorem sieve_sifted (T : Finset ℕ) (N D Y : ℕ) (hg : Good T D Y) :
    (sieve T N D Y hg).siftedSum = (((range N).filter fun n => (wheel D Y).Coprime (code T n)).card:ℝ) := by
  unfold BoundingSieve.siftedSum
  change (∑ c∈(range N).image (code T),if (wheel D Y).Coprime c then (((range N).filter fun n => code T n=c).card:ℝ) else 0)=_
  rw [←fiber_count T N (fun c => (wheel D Y).Coprime c)]
  push_cast
  rfl

theorem card_le_prime_term (T : Finset ℕ) (N D Y p : ℕ) (hg : Good T D Y) (hp : p∈primes D Y) :
    (T.card:ℝ)/p ≤ (sieve T N D Y hg).selbergTerms p := by
  have hp' := (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2
  rw [BoundingSieve.selbergTerms_apply,hp'.primeFactors,prod_singleton]
  change (T.card:ℝ)/p ≤ rho T p*(1-rho T p)⁻¹
  rw [rho_good_prime hg hp,←div_eq_mul_inv]
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp'.pos
  have hlt : (T.card:ℝ)<p := by exact_mod_cast (hg.2 p hp).1
  have h1 : 0<1-(T.card:ℝ)/p := sub_pos.2 ((div_lt_one hp0).2 hlt)
  rw [le_div_iff₀ h1]
  nlinarith [sq_nonneg ((T.card:ℝ)/p)]

theorem sifted_bound (T : Finset ℕ) (N D Y R : ℕ) (hg : Good T D Y) (hR : 1≤R) :
    (sieve T N D Y hg).siftedSum ≤ (N:ℝ)/truncatedSelbergDenominator (sieve T N D Y hg) R+
      ((R:ℝ)^2+1)^3*(R:ℝ)^2 := by
  apply Energy.sifted_le _ _ hR (sq_nonneg _)
  intro d hd hle
  exact (sieve_rem T N D Y d hg (Nat.mem_divisors.1 hd).1).trans (by exact_mod_cast hle)

private theorem large_prime {D Y p : ℕ} (hp : p.Prime) (hl : Y<p) : (wheel D Y).Coprime p := by
  apply (hp.coprime_iff_not_dvd.2 ?_).symm
  intro hh
  exact hl.not_ge (Nat.mem_primesLE.1 (mem_filter.1 (mem_wheel hp hh)).1).1

theorem primeTuples_le_sifted (T : Finset ℕ) (N D Y : ℕ) (hg : Good T D Y) :
    ((primeTuples T N).card:ℝ) ≤ (sieve T N D Y hg).siftedSum+(T.card:ℝ)*(2*Y+1) := by
  classical
  let K := (range N).filter fun n => (wheel D Y).Coprime (code T n)
  let I (t : ℕ) := Icc (t-Y) (t+Y)
  have hs : primeTuples T N ⊆ K ∪ T.biUnion I := by
    intro n hn
    obtain ⟨hN,hp⟩ := mem_filter.1 hn
    by_cases h : ∀t∈T,Y<Nat.dist n t
    · exact mem_union_left _ (mem_filter.2 ⟨hN,Nat.coprime_prod_right_iff.2
        (fun t ht => large_prime (hp t ht) (h t ht))⟩)
    push Not at h
    obtain ⟨t,ht,hd⟩ := h
    apply mem_union_right
    refine mem_biUnion.2 ⟨t,ht,?_⟩
    change n∈Icc (t-Y) (t+Y)
    apply mem_Icc.2
    simp only [Nat.dist] at hd
    omega
  have hi : (T.biUnion I).card ≤ T.card*(2*Y+1) := calc
    _ ≤ ∑t∈T,(I t).card := card_biUnion_le
    _ ≤ ∑_t∈T,(2*Y+1) := sum_le_sum fun t _ => by
      change (Icc (t-Y) (t+Y)).card ≤ 2*Y+1
      rw [Nat.card_Icc]
      omega
    _ = _ := by simp
  rw [sieve_sifted]
  exact_mod_cast ((card_le_card hs).trans (card_union_le ..)).trans (Nat.add_le_add_left hi K.card)

/-- Uniform upper bound for the actual simultaneous prime conditions. -/
theorem primeTuples_selberg (T : Finset ℕ) (N D Y R : ℕ) (hg : Good T D Y) (hR : 1≤R) :
    ((primeTuples T N).card:ℝ) ≤ (N:ℝ)/truncatedSelbergDenominator (sieve T N D Y hg) R +
      ((R:ℝ)^2+1)^3*(R:ℝ)^2 + (T.card:ℝ)*(2*Y+1) :=
  (primeTuples_le_sifted T N D Y hg).trans (add_le_add_left (sifted_bound T N D Y R hg hR) _)

end A399669.TupleSieve
#print axioms A399669.TupleSieve.card_le_prime_term
#print axioms A399669.TupleSieve.primeTuples_selberg
