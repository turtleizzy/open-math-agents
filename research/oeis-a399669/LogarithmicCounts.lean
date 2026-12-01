import PreviousPartitions

namespace A399669
open Filter Topology

/-- Only a lower prime count in each fixed reduced progression enters the combinatorial argument. -/
def PrimeProgressionLower : Prop := ∀ m a B : ℕ, 0 < m → a.Coprime m →
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
    c*((X:ℝ)/Real.log X) ≤ ((primes_through m a B X).card:ℝ)

theorem progressionMass_lower_of_prime_counts (growth : PrimeProgressionLower) (L m a B : ℕ) (hm : 0 < m) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop,
      c*((X:ℝ)/Real.log X)^2 ≤ (previousMass L m a B X:ℝ) :=
  previousMass_of_growth L m a B hm _ id
    ((eventually_ge_atTop (2:ℕ)).mono fun X hX => by
      apply div_nonneg (by positivity)
      exact Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))) growth

/-- No index up to X can contain more distinct new prime summands than there are primes through 2X. -/
lemma counts_le_primeCounting {L n X : ℕ} (hn : n ≤ X) : (newAcross L n).card ≤ (2*X).primeCounting := by
  apply (Finset.card_le_card (t:=Nat.primesLE (2*X)) ?_).trans_eq (Nat.primesLE_card_eq_primeCounting ..)
  intro p hp
  obtain ⟨hr,hpr,_⟩ := Finset.mem_filter.1 hp
  exact Nat.mem_primesLE.2 ⟨by have := Finset.mem_range.1 hr;omega,hpr⟩

/-- The indices through X with more than T new prime summands. -/
noncomputable def richAbove (L m a X : ℕ) (T : ℝ) : Finset ℕ := by
  classical exact (Finset.range (X+1)).filter fun n => L<n ∧ n ≡ a [MOD m] ∧ T < ((newAcross L n).card:ℝ)

theorem mass_le_rich {L m a X : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    (previousMass L m a L X:ℝ) ≤ ((X:ℝ)+1)*T+(richAbove L m a X T).card*((2*X).primeCounting:ℝ) := by
  classical
  let I := (Finset.range (X+1)).filter fun n => L < n ∧ n ≡ a [MOD m]
  let G := richAbove L m a X T
  have hpoint (n : ℕ) (hn : n∈I) : ((newAcross L n).card:ℝ) ≤ T+
      (if n∈G then ((2*X).primeCounting:ℝ) else 0) := by
    obtain ⟨hx,hnL,hm⟩ := Finset.mem_filter.1 hn
    have hnx : n≤X := by have := Finset.mem_range.1 hx;omega
    by_cases hg : n∈G
    · rw [if_pos hg]
      linarith [show ((newAcross L n).card:ℝ) ≤ (2*X).primeCounting by exact_mod_cast counts_le_primeCounting hnx]
    · rw [if_neg hg,add_zero]
      exact le_of_not_gt fun h => hg (Finset.mem_filter.2 ⟨hx,hnL,hm,h⟩)
  have hcard : I.card ≤ X+1 := (Finset.card_le_card (Finset.filter_subset ..)).trans_eq (Finset.card_range _)
  have hi : (I.filter (·∈G)).card ≤ G.card := Finset.card_le_card (fun n hn => (Finset.mem_filter.1 hn).2)
  have hh := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, Finset.sum_const,←Finset.sum_filter,nsmul_eq_mul] at hh
  unfold previousMass
  push_cast
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (I.card:ℝ) ≤ X+1) hT)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)))

/-- Chebyshev's prime-count upper bound controls the maximum contribution of a single index. -/
theorem uniform_count_cap :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      ((2*X).primeCounting:ℝ) ≤ C*((X:ℝ)/Real.log X) := by
  let C := 2*(Real.log 4+1)
  have h4 := Real.log_pos (by norm_num : (1:ℝ)<4)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  have ht : Tendsto (fun X : ℕ => 2*(X:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num)),
    eventually_ge_atTop (2:ℕ)] with X hh hX
  have hx : 1 < (X:ℝ) := by exact_mod_cast (show 1<X by omega)
  have hlog := Real.log_pos hx
  have hlog2 := Real.log_le_log (by linarith : (0:ℝ)<X) (by linarith : (X:ℝ) ≤ 2*X)
  have hfloor : ⌊2*(X:ℝ)⌋₊ = 2*X := by exact_mod_cast (Nat.floor_natCast (2*X) : ⌊((2*X:ℕ):ℝ)⌋₊ = 2*X)
  change (⌊2*(X:ℝ)⌋₊.primeCounting:ℝ) ≤ _ at hh
  rw [hfloor] at hh
  refine hh.trans ?_
  calc
    _ ≤ (Real.log 4+1)*(2*X)/Real.log X := div_le_div_of_nonneg_left (by positivity) hlog hlog2
    _ = C*((X:ℝ)/Real.log X) := by dsimp [C];ring

/-- A positive constant times X/log X indices each have more than a constant times
X/(log X)^2 new prime summands, in any prescribed progression. -/
theorem many_logarithmic_of_prime_counts (growth : PrimeProgressionLower) (L m a : ℕ) (hm : 0 < m) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ᶠ X : ℕ in atTop,
      d*((X:ℝ)/Real.log X) ≤ (richAbove L m a X (c*X/(Real.log X)^2)).card := by
  obtain ⟨b,hb,hM⟩ := progressionMass_lower_of_prime_counts growth L m a L hm
  obtain ⟨C,hC,hU⟩ := uniform_count_cap
  refine ⟨b/4,b/(2*C),by positivity,by positivity,?_⟩
  filter_upwards [hM,hU,eventually_ge_atTop (2:ℕ)] with X hmass hcap hX
  let W := (X:ℝ)/Real.log X
  let T := (b/4)*X/(Real.log X)^2
  let G := ((richAbove L m a X T).card:ℝ)
  have hx : 1 < (X:ℝ) := by exact_mod_cast (show 1<X by omega)
  have hlog := Real.log_pos hx
  have hW : 0 < W := by dsimp [W];positivity
  have hT : 0 ≤ T := by dsimp [T];positivity
  have hg : 0 ≤ G := by dsimp [G];positivity
  have hsplit : (previousMass L m a L X:ℝ) ≤ ((X:ℝ)+1)*T+G*((2*X).primeCounting:ℝ) :=
    mass_le_rich hT
  have hbad : ((X:ℝ)+1)*T ≤ b/2*W^2 := calc
    _ ≤ (2*(X:ℝ))*T := mul_le_mul_of_nonneg_right (by linarith) hT
    _ = _ := by dsimp [T,W];ring
  have hrich : G*((2*X).primeCounting:ℝ) ≤ G*(C*W) := mul_le_mul_of_nonneg_left hcap hg
  change b*W^2 ≤ _ at hmass
  change (b/(2*C))*W ≤ G
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*C)]
  apply le_of_mul_le_mul_right (a:=W) _ hW
  nlinarith only [hmass,hsplit,hbad,hrich]

end A399669
#print axioms A399669.progressionMass_lower_of_prime_counts
#print axioms A399669.mass_le_rich

#print axioms A399669.uniform_count_cap
#print axioms A399669.many_logarithmic_of_prime_counts
