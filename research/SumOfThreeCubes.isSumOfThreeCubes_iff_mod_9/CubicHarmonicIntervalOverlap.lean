import DegreeOneCubicBins

/-! Bounded overlap of the exceptional-prime intervals on logarithmic scales. -/
noncomputable section
namespace ThreeCubesResearch.DegreeOnePrimeEuler

open Finset Filter PrimeDenominatorForms
open scoped Classical Topology

def exceptionalMass (E : ℕ → Prop) (X : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesBelow (X+1)).filter E, (1:ℝ)/p

def exceptionalWindow (E : ℕ → Prop) (t : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesBelow (t^13001+1)).filter (fun p => t < p^8 ∧ E p), (1:ℝ)/p

private def cutoff (j : ℕ) := 2^(1000*2^j)

private theorem cutoff_mono : Monotone cutoff := by
  intro x y h
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))

private theorem index_lt_cutoff (j : ℕ) : j < cutoff j := by
  have h := Nat.lt_pow_self (by decide : 1<2) (n:=j)
  have e : 2^j ≤ 1000*2^j := Nat.le_mul_of_pos_left _ (by decide)
  exact h.trans (e.trans_lt (Nat.lt_pow_self (by decide : 1<2) (n:=1000*2^j)))

private theorem endpoints {i j : ℕ} (hi : i<8000) :
    (cutoff j)^8 ≤ baseAt 8000 j i ∧ (baseAt 8000 j i)^13001 ≤ cutoff (j+18) := by
  simp only [cutoff,baseAt,←pow_mul]
  constructor <;> apply Nat.pow_le_pow_right (by decide)
  · calc
      _ = 8000*2^j := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · rw [pow_add]
    have hh : (8000+i)*13001 ≤ 1000*2^18 := by omega
    calc
      _ = ((8000+i)*13001)*2^j := by ring
      _ ≤ (1000*2^18)*2^j := Nat.mul_le_mul_right _ hh
      _ = _ := by ring

private theorem mass_mono (E : ℕ→Prop) : Monotone (exceptionalMass E) := by
  intro x y h
  exact sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (Nat.primesBelow_mono (Nat.succ_le_succ h))) (by intros; positivity)

private theorem window_sum_le (E : ℕ→Prop) {t top x y : ℕ}
    (lo : x^8≤t) (up : top≤y) (xy : x≤y) :
    (∑ p ∈ (Nat.primesBelow (top+1)).filter (fun p => t<p^8 ∧ E p), (1:ℝ)/p) ≤
      exceptionalMass E y-exceptionalMass E x := by
  unfold exceptionalMass
  rw [←sum_sdiff_eq_sub (filter_subset_filter E (Nat.primesBelow_mono (Nat.succ_le_succ xy)))]
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
  intro p h
  apply Finset.mem_sdiff.mpr
  simp only [mem_filter,Nat.mem_primesBelow] at h ⊢
  refine ⟨⟨⟨by omega,h.1.2⟩,h.2.2⟩,?_⟩
  rintro ⟨⟨less,_⟩,_⟩
  have le : p≤x := by omega
  exact (not_lt_of_ge ((Nat.pow_le_pow_left le 8).trans lo)) h.2.1

private theorem window_le (E : ℕ→Prop) {i j : ℕ} (hi : i<8000) :
    exceptionalWindow E (baseAt 8000 j i) ≤
      exceptionalMass E (cutoff (j+18))-exceptionalMass E (cutoff j) :=
  window_sum_le E (endpoints (j:=j) hi).1 (endpoints (j:=j) hi).2
    (cutoff_mono (Nat.le_add_right j 18))

private theorem potential_step (f : ℕ→ℝ) (j n : ℕ) :
    (∑ k ∈ range n, f (j+1+k))-(∑ k ∈ range n, f (j+k))=f (j+n)-f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,show j+1+n=j+(n+1) by omega]
    linarith

private theorem bin_linear (a b c d : ℤ) (irr : Irreducible (polynomial a b c d)) (E : ℕ→Prop)
    (localBound : ∀ ε : ℝ, 0<ε → ∀ᶠ t : ℕ in atTop,
      rootSum a b c d (t^9000)-rootSum a b c d (t^8000) ≤ 5040*exceptionalWindow E t+ε) :
    ∃ C D : ℝ, 0<C ∧ ∀ᶠ j : ℕ in atTop, j*Real.log 2 ≤ C*exceptionalMass E (cutoff (j+18))+D := by
  obtain ⟨A,D,hA,lower⟩ := cumulated_bins a b c d irr (m:=8000) (n:=9000) (by decide) (by decide)
  have logpos : 0<Real.log 2 := Real.log_pos (by norm_num)
  let ε := Real.log 2/(16000*A)
  have pos : 0<ε := by dsimp [ε]; positivity
  obtain ⟨L,localAt⟩ := eventually_atTop.mp (localBound ε pos)
  let S (j : ℕ) := ∑ i ∈ range 8000, binMass (rootSum a b c d) 8000 9000 j i
  let f (j : ℕ) := exceptionalMass E (cutoff j)
  let V (j : ℕ) := ∑ k ∈ range 18, f (j+k)
  let S₀ := ∑ j ∈ range L, S j
  have incr (j : ℕ) (hj : L≤j) : S j ≤ (8000*5040)*(V (j+1)-V j)+8000*ε := by
    have lo (i : ℕ) : j≤baseAt 8000 j i := by
      apply (index_lt_cutoff j).le.trans
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
    have bounds (i : ℕ) (hi : i<8000) : binMass (rootSum a b c d) 8000 9000 j i ≤
        5040*(f (j+18)-f j)+ε := by
      have h := localAt _ (hj.trans (lo i))
      exact h.trans (by linarith [window_le E (j:=j) hi])
    have sumle := sum_le_sum (s:=range 8000) (fun i hi => bounds i (mem_range.mp hi))
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at sumle
    rw [show V (j+1)-V j=f (j+18)-f j from potential_step f j 18]
    dsimp only [S]
    linarith
  have upper (k : ℕ) : ∑ j ∈ range (L+k), S j ≤ S₀+(8000*5040)*(V (L+k)-V L)+k*(8000*ε) := by
    induction k with
    | zero => simp [S₀]
    | succ k ih =>
      rw [←Nat.add_assoc,sum_range_succ,Nat.cast_succ]
      linarith [incr (L+k) (by omega)]
  have fm : Monotone f := (mass_mono E).comp cutoff_mono
  have Vle (j : ℕ) : V j ≤ 18*f (j+18) := by
    calc
      _ ≤ ∑ _k ∈ range 18, f (j+18) := sum_le_sum (fun k h => fm (by have := mem_range.mp h; omega))
      _ = _ := by simp
  have Vpos : 0≤V L := by
    apply sum_nonneg
    intro k _
    exact sum_nonneg (by intros; positivity)
  have Leq : A*(8000*ε)=Real.log 2/2 := by dsimp [ε]; field_simp; norm_num
  refine ⟨2*A*(8000*5040)*18,2*(A*S₀+D),by positivity,?_⟩
  filter_upwards [lower,eventually_ge_atTop L] with j hlow hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  change ((L+k:ℕ):ℝ)*Real.log 2 ≤ A*(∑ j ∈ range (L+k), S j)+D at hlow
  have hsum := (upper k).trans (show _≤S₀+(8000*5040)*(18*f (L+k+18))+k*(8000*ε) by
    linarith [Vle (L+k)])
  have hmul := mul_le_mul_of_nonneg_left hsum hA.le
  rw [show A*(S₀+8000*5040*(18*f (L+k+18))+k*(8000*ε)) =
      A*S₀+A*(8000*5040)*18*f (L+k+18)+k*(A*(8000*ε)) by ring,Leq] at hmul
  change ((L+k:ℕ):ℝ)*Real.log 2 ≤ 2*A*(8000*5040)*18*f (L+k+18)+2*(A*S₀+D)
  rw [Nat.cast_add] at hlow ⊢
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) logpos.le]

private theorem loglog_cutoff (j : ℕ) :
    Real.log (Real.log (cutoff j : ℝ))=j*Real.log 2 + Real.log (1000*Real.log 2) := by
  simp only [cutoff,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Real.log_pow]
  rw [show (1000:ℝ)*2^j*Real.log 2=2^j*(1000*Real.log 2) by ring,
    Real.log_mul (by positivity) (by positivity),Real.log_pow]

private theorem brackets (U : ℕ→ℕ) (big : ∀ j, j<U j) (I X : ℕ)
    (hX : U (I+18)≤X) : ∃ j, I≤j ∧ U (j+18)≤X ∧ X<U (j+1+18) := by
  let ok (j : ℕ) := U (j+18)≤X
  let j := Nat.findGreatest ok X
  have IX : I≤X := (Nat.le_add_right I 18).trans ((big _).le.trans hX)
  have IJ : I≤j := Nat.le_findGreatest IX hX
  have small : U (j+18)≤X := Nat.findGreatest_spec (P:=ok) IX hX
  have jX : j<X := (Nat.le_add_right j 18).trans_lt ((big _).trans_le small)
  have large : X < U (j+1+18) :=
    lt_of_not_ge (Nat.findGreatest_is_greatest (P:=ok) (by change j<j+1; omega) (by omega))
  exact ⟨j,IJ,small,large⟩

set_option maxHeartbeats 900000 in
theorem lower_density_of_windows (a b c d : ℤ) (irr : Irreducible (polynomial a b c d)) (E : ℕ→Prop)
    (localBound : ∀ ε : ℝ, 0<ε → ∀ᶠ t : ℕ in atTop,
      rootSum a b c d (t^9000)-rootSum a b c d (t^8000) ≤ 5040*exceptionalWindow E t+ε) :
    ∃ c₀ : ℝ, 0<c₀ ∧ ∀ᶠ X : ℕ in atTop, c₀*Real.log (Real.log X) ≤ exceptionalMass E X := by
  obtain ⟨C,D,hC,bound⟩ := bin_linear a b c d irr E localBound
  obtain ⟨L,lo⟩ := eventually_atTop.mp bound
  have logpos : 0<Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨L₁,high⟩ := exists_nat_gt ((2*D+19*Real.log 2+Real.log (1000*Real.log 2))/Real.log 2)
  let I := max L L₁
  refine ⟨1/(2*C),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (cutoff (I+18))] with X hX
  obtain ⟨j,IJ,small,large⟩ := brackets cutoff index_lt_cutoff I X hX
  have Xpos : 1<X := (show 1≤I+18 by omega).trans_lt ((index_lt_cutoff _).trans_le hX)
  have Xrpos : 0<(X:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt Xpos)
  have hlarge : Real.log (Real.log X)≤Real.log (Real.log (cutoff (j+1+18):ℝ)) := by
    apply Real.log_le_log
    · apply Real.log_pos
      exact_mod_cast Xpos
    · apply Real.log_le_log Xrpos
      exact Nat.cast_le.mpr large.le
  rw [loglog_cutoff,Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hlarge
  have low := lo j ((Nat.le_max_left L L₁).trans IJ)
  have upmass := mul_le_mul_of_nonneg_left (mass_mono E small) hC.le
  have hj₁ : (L₁:ℝ)≤j := by exact_mod_cast (Nat.le_max_right L L₁).trans IJ
  have enough := ((div_lt_iff₀ logpos).mp high).trans_le (mul_le_mul_of_nonneg_right hj₁ logpos.le)
  rw [one_div,←div_eq_inv_mul,div_le_iff₀ (by positivity)]
  nlinarith only [hlarge,low,upmass,enough]

#print axioms lower_density_of_windows

end ThreeCubesResearch.DegreeOnePrimeEuler
