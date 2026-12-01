import GapPrimeSieveGrowth

namespace A399669
open Filter Finset Real Topology

/-- All ordered ordinary Goldbach summands for the even number 2n+2. -/
def ordinarySummands (n : ℕ) : Finset ℕ :=
  (range (2*n+3)).filter fun p => p.Prime ∧ (2*n+2-p).Prime

/-- The strict project endpoint first agrees with the full ordered Goldbach
count at n=2; the excluded representation at n=1 is 4=2+2. -/
theorem newAcross_zero_eq_ordinary (n : ℕ) (hn : 1<n) :
    newAcross 0 n = ordinarySummands n := by
  ext p
  simp only [newAcross,ordinarySummands,mem_filter,mem_range,
    Icc_eq_empty_of_lt (by decide : 0<1),notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
  constructor
  · rintro ⟨h,hp,hq⟩
    exact ⟨by omega,hp,hq⟩
  · rintro ⟨h,hp,hq⟩
    have hq2 := hq.two_le
    refine ⟨?_,hp,hq⟩
    by_contra! he
    have ep : p=2*n := by omega
    have hd : 2∣p := ep ▸ dvd_mul_right 2 n
    have := hp.eq_one_or_self_of_dvd 2 hd
    omega

theorem ordinary_endpoint_one :
    ordinarySummands 1 = {2} ∧ newAcross 0 1 = ∅ := by decide

/-- Increasing the history can only remove summands. -/
theorem newAcross_antitone (n : ℕ) : Antitone fun L => newAcross L n := by
  intro i j hij p hp
  obtain ⟨hr,hp,hq,hprev⟩ := mem_filter.1 hp
  exact mem_filter.2 ⟨hr,hp,hq,fun k hk => hprev k (mem_Icc.2 ⟨(mem_Icc.1 hk).1,(mem_Icc.1 hk).2.trans hij⟩)⟩

def removedSummands (L n : ℕ) : ℕ := (ordinarySummands n).card-(newAcross L n).card

def typicalIndices (m a X : ℕ) : Finset ℕ :=
  (range (X+1)).filter fun n => 1<n ∧ n ≡ a [MOD m]

noncomputable def lossExceptions (m a X : ℕ) (L : ℕ → ℕ) (T : ℕ → ℝ) : Finset ℕ :=
  (typicalIndices m a X).filter fun n => T n ≤ (removedSummands (L n) n:ℝ)

theorem removedSummands_mono (n : ℕ) : Monotone fun L => removedSummands L n := by
  intro i j hij
  exact Nat.sub_le_sub_left (card_le_card (newAcross_antitone n hij)) _

private lemma loss_identity {n : ℕ} (hn : 1<n) (L : ℕ) :
    (removedSummands L n:ℝ) = ((ordinarySummands n).card:ℝ)-(newAcross L n).card := by
  have hs := card_le_card (newAcross_antitone n (Nat.zero_le L))
  change (newAcross L n).card ≤ (newAcross 0 n).card at hs
  rw [newAcross_zero_eq_ordinary n hn] at hs
  exact Nat.cast_sub hs

/-- The total number of lost ordered Goldbach summands is o(X²/log² X). -/
theorem loss_mass_tendsto_zero (m a : ℕ) (hm : 0 < m) (H : ℕ → ℕ)
    (hH : Tendsto (fun X : ℕ => (H X:ℝ)/log X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (∑ n∈typicalIndices m a X,(removedSummands (H X) n:ℝ))*(log X/X)^2)
      atTop (𝓝 0) := by
  have ht := (previousMass_asymptotic 0 m a 1 hm).sub (growing_mean_of_shift_bound averageShiftBound m a 1 hm H hH)
  rw [sub_self] at ht
  refine ht.congr (fun X => ?_)
  rw [←sub_mul]
  congr 1
  change ((∑ n∈typicalIndices m a X,(newAcross 0 n).card:ℕ):ℝ)-
      ((∑ n∈typicalIndices m a X,(newAcross (H X) n).card:ℕ):ℝ) = _
  rw [Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
  exact sum_congr rfl fun n hn => by
    have hi := (mem_filter.1 hn).2.1
    rw [newAcross_zero_eq_ordinary n hi,loss_identity hi]

/-- Markov's inequality for the actual summand deficit. A different history
may be used at every index provided H(X) bounds it on this interval. -/
theorem loss_exceptions_global (m a : ℕ) (hm : 0 < m) (H : ℕ → ℕ)
    (hH : Tendsto (fun X : ℕ => (H X:ℝ)/log X) atTop (𝓝 0)) (L : ℕ → ℕ → ℕ)
    (hL : ∀ X n, n∈typicalIndices m a X → L X n ≤ H X) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun X : ℕ => ((lossExceptions m a X (L X) (fun _ => ε*X/(log X)^2)).card:ℝ)/X)
      atTop (𝓝 0) := by
  have ht := (loss_mass_tendsto_zero m a hm H hH).div_const ε
  rw [zero_div] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ ht
  filter_upwards [eventually_ge_atTop (2:ℕ)] with X hX
  have hx : 1<(X:ℝ) := by exact_mod_cast (show 1<X by omega)
  have hx0 : 0<(X:ℝ) := by linarith
  have hl := log_pos hx
  let E := lossExceptions m a X (L X) (fun _ => ε*X/(log X)^2)
  let I := typicalIndices m a X
  let T := ε*X/(log X)^2
  have hs : (E.card:ℝ)*T ≤ ∑ n∈I,(removedSummands (H X) n:ℝ) := by
    rw [←nsmul_eq_mul,←sum_const]
    apply (sum_le_sum (g:=fun n => (removedSummands (H X) n:ℝ)) (fun n hn => ?_)).trans
      (sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => by positivity))
    exact (mem_filter.1 hn).2.trans (Nat.cast_le.2 (removedSummands_mono n (hL X n (mem_filter.1 hn).1)))
  change (E.card:ℝ)/X ≤ _/ε
  calc
    _ = ((E.card:ℝ)*T)*(log X/X)^2/ε := by dsimp [T];field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) hε.le


/-- At individual scale n/log² n the lost proportion still tends to zero in
each fixed arithmetic progression. -/
theorem loss_exceptions_local (m a : ℕ) (hm : 0 < m) (H : ℕ → ℕ)
    (hH : Tendsto (fun X : ℕ => (H X:ℝ)/log X) atTop (𝓝 0)) (L : ℕ → ℕ → ℕ)
    (hL : ∀ X n, n∈typicalIndices m a X → L X n ≤ H X) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun X : ℕ => ((lossExceptions m a X (L X) (fun n => ε*n/(log n)^2)).card:ℝ)/X)
      atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall fun _ => lt_of_lt_of_le hb (by positivity)
  intro b hb
  let δ := b/2
  have hδ : 0<δ := by dsimp [δ];positivity
  have hglobal := loss_exceptions_global m a hm H hH L hL (ε*δ) (mul_pos hε hδ)
  filter_upwards [hglobal.eventually (gt_mem_nhds hδ),eventually_ge_atTop (2:ℕ)] with X hg hX
  let F := lossExceptions m a X (L X) (fun n => ε*n/(log n)^2)
  let G := lossExceptions m a X (L X) (fun _ => ε*δ*X/(log X)^2)
  let D := Ioc 0 ⌊δ*X⌋₊
  have hx : 1<(X:ℝ) := by exact_mod_cast (show 1<X by omega)
  have hx0 : 0<(X:ℝ) := by linarith
  have hsub : F ⊆ D ∪ G := by
    intro n hn
    obtain ⟨hi,hcrit⟩ := mem_filter.1 hn
    obtain ⟨hnX,hn1,_⟩ := mem_filter.1 hi
    have hnX' : n≤X := Nat.lt_succ_iff.1 (mem_range.1 hnX)
    by_cases hsmall : n ≤ ⌊δ*X⌋₊
    · exact mem_union_left _ (mem_Ioc.2 ⟨by omega,hsmall⟩)
    refine mem_union_right _ (mem_filter.2 ⟨hi,le_trans ?_ hcrit⟩)
    have hnreal : 1<(n:ℝ) := by exact_mod_cast hn1
    have hnlarge : δ*X ≤ (n:ℝ) := le_of_not_ge (fun he => hsmall ((Nat.le_floor_iff (by positivity)).2 he))
    have hlog : log (n:ℝ) ≤ log (X:ℝ) := Real.log_le_log (by linarith) (by exact_mod_cast hnX')
    calc
      ε*δ*X/(log X)^2 = ε*(δ*X)/(log X)^2 := by ring
      _ ≤ ε*n/(log n)^2 := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnlarge hε.le) (by positivity [log_pos hnreal])
        exact pow_le_pow_left₀ (log_pos hnreal).le hlog 2
  have hh := (card_le_card hsub).trans (card_union_le D G)
  have hsmall : (D.card:ℝ) ≤ δ*X := by simpa [D] using Nat.floor_le (show 0≤δ*(X:ℝ) by positivity)
  have hh' : (F.card:ℝ) ≤ (D.card:ℝ)+G.card := by exact_mod_cast hh
  change (G.card:ℝ)/X<δ at hg
  change (F.card:ℝ)/X<b
  apply (div_lt_iff₀ hx0).2
  have := (div_lt_iff₀ hx0).1 hg
  dsimp [δ] at *
  linarith

/-- Exceptions to an arbitrary almost-all lower bound on a sequence of
ordered summand counts. F is the natural value of the lower bound at n. -/
noncomputable def lowerExceptions (m a X : ℕ) (counts : ℕ → ℕ) (F : ℕ → ℝ) : Finset ℕ :=
  (typicalIndices m a X).filter fun n => (counts n:ℝ) < F n

/-- Every density-one lower bound on ordinary Goldbach transfers to the new
summands with an arbitrarily small additive loss at their natural scale. -/
theorem transfer_ordinary_lower (m a : ℕ) (hm : 0 < m) (H : ℕ → ℕ)
    (hH : Tendsto (fun X : ℕ => (H X:ℝ)/log X) atTop (𝓝 0)) (L : ℕ → ℕ → ℕ)
    (hL : ∀ X n, n∈typicalIndices m a X → L X n ≤ H X) (F : ℕ → ℝ)
    (hF : Tendsto (fun X : ℕ => ((lowerExceptions m a X (fun n => (ordinarySummands n).card) F).card:ℝ)/X)
      atTop (𝓝 0)) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun X : ℕ => ((lowerExceptions m a X (fun n => (newAcross (L X n) n).card)
      (fun n => F n-ε*n/(log n)^2)).card:ℝ)/X) atTop (𝓝 0) := by
  have hz := hF.add (loss_exceptions_local m a hm H hH L hL ε hε)
  rw [add_zero] at hz
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun X => ?_) hz
  let A := lowerExceptions m a X (fun n => (ordinarySummands n).card) F
  let D := lossExceptions m a X (L X) (fun n => ε*n/(log n)^2)
  have hsub : lowerExceptions m a X (fun n => (newAcross (L X n) n).card)
      (fun n => F n-ε*n/(log n)^2) ⊆ A ∪ D := by
    intro n hn
    obtain ⟨hi,hs⟩ := mem_filter.1 hn
    by_cases h : ((ordinarySummands n).card:ℝ)<F n
    · exact mem_union_left _ (mem_filter.2 ⟨hi,h⟩)
    refine mem_union_right _ (mem_filter.2 ⟨hi,?_⟩)
    rw [loss_identity ((mem_filter.1 hi).2.1)]
    linarith
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_le_card hsub).trans (card_union_le A D)

end A399669
#print axioms A399669.loss_exceptions_global
#print axioms A399669.loss_exceptions_local
#print axioms A399669.transfer_ordinary_lower
