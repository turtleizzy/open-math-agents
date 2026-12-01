import TruncatedOptimalWeights

namespace A399669.Energy
open MathlibNt.SieveTheory.LiuWeight

private lemma lambda_abs (S : BoundingSieve) (R d : ℕ) (hR : 1≤R) :
    |BoundingSieve.lambdaSquared (truncatedSelbergOptimalLambda S R) d| ≤ (d:ℝ)^2 := by
  let w := truncatedSelbergOptimalLambda S R
  have hw (u : ℕ) : |w u| ≤ 1 := abs_truncatedSelbergOptimalLambda_le_one S (d:=u) hR
  have hone (u v : ℕ) : |if d=u.lcm v then w u*w v else 0| ≤ 1 := by
    split
    · rw [abs_mul]
      simpa using mul_le_mul (hw u) (hw v) (abs_nonneg _) zero_le_one
    · norm_num
  change |∑ u∈d.divisors,∑ v∈d.divisors,if d=u.lcm v then w u*w v else 0| ≤ _
  calc
    _ ≤ ∑ u∈d.divisors,∑ v∈d.divisors,|if d=u.lcm v then w u*w v else 0| :=
      (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs ..)
    _ ≤ ∑ _u∈d.divisors,∑ _v∈d.divisors,(1:ℝ) :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hone u v
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one,pow_two]
      gcongr <;> exact_mod_cast Nat.card_divisors_le_self d

private lemma lambda_zero (S : BoundingSieve) {R d : ℕ} (hd : R^2<d) :
    BoundingSieve.lambdaSquared (truncatedSelbergOptimalLambda S R) d = 0 := by
  apply Finset.sum_eq_zero
  intro u hud
  apply Finset.sum_eq_zero
  intro v hvd
  split
  · rename_i he
    by_contra hn
    have hu := (truncatedSelbergOptimalLambda_support (left_ne_zero_of_mul hn)).2
    have hv := (truncatedSelbergOptimalLambda_support (right_ne_zero_of_mul hn)).2
    have hle : u.lcm v ≤ R^2 := (Nat.lcm_le_mul (Nat.pos_of_mem_divisors hud) (Nat.pos_of_mem_divisors hvd)).trans (by rw [pow_two];gcongr)
    omega
  · rfl

/-- A uniform remainder on moduli up to R² suffices. The coarse polynomial
cost is absorbed by choosing a small fixed power of the box length for R. -/
theorem sifted_le (S : BoundingSieve) (R : ℕ) (hR : 1≤R) {E : ℝ} (hE : 0≤E)
    (hrem : ∀ d∈S.prodPrimes.divisors,d≤R^2 → |S.rem d| ≤ E) :
    S.siftedSum ≤ S.totalMass / truncatedSelbergDenominator S R + ((R:ℝ)^2+1)^3*E := by
  let f := BoundingSieve.lambdaSquared (truncatedSelbergOptimalLambda S R)
  have hh := S.siftedSum_le_mainSum_errSum_of_upperMoebius f
    (BoundingSieve.upperMoebius_lambdaSquared _ (truncatedSelbergOptimalLambda_one S hR))
  rw [show S.mainSum f=1/truncatedSelbergDenominator S R from mainSum_truncatedSelbergOptimalLambda S hR,
    ←mul_div_assoc,mul_one] at hh
  apply hh.trans
  apply add_le_add_right
  let I := S.prodPrimes.divisors.filter fun d => d≤R^2
  have he : S.errSum f = ∑ d∈I,|f d| * |S.rem d| := by
    unfold BoundingSieve.errSum
    apply (Finset.sum_subset (Finset.filter_subset ..) ?_).symm
    intro d hd hn
    have hl : R^2<d := lt_of_not_ge fun hh => hn (Finset.mem_filter.2 ⟨hd,hh⟩)
    simp [f,lambda_zero S hl]
  rw [he]
  have hi : I.card ≤ R^2+1 := (Finset.card_le_card (t:=Finset.range (R^2+1)) (fun d hd =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hd).2))).trans_eq (Finset.card_range _)
  have hb (d : ℕ) (hd : d∈I) : |f d| * |S.rem d| ≤ ((R:ℝ)^2+1)^2*E := by
    apply mul_le_mul _ (hrem d (Finset.mem_filter.1 hd).1 (Finset.mem_filter.1 hd).2) (abs_nonneg _) (by positivity)
    apply (lambda_abs S R d hR).trans
    gcongr
    exact (show (d:ℝ) ≤ (R:ℝ)^2 by exact_mod_cast (Finset.mem_filter.1 hd).2).trans (by linarith)
  have h := Finset.sum_le_card_nsmul I _ _ hb
  rw [nsmul_eq_mul] at h
  apply h.trans
  calc
    _ ≤ ((R:ℝ)^2+1)*(((R:ℝ)^2+1)^2*E) := by gcongr;exact_mod_cast hi
    _ = _ := by ring

end A399669.Energy
#print axioms A399669.Energy.sifted_le
