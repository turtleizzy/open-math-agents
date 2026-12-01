import DensityMoments

namespace SomuTran.Density

private lemma markov {W : ℕ} (A : Finset ℕ) (hA : A ⊆ Finset.range W)
    (f : ℕ → ℝ) (hpos : ∀ n, 0 ≤ f n) (c : ℝ) (h : ∀ n∈A,c ≤ f n) :
    A.card*c ≤ ∑ n∈Finset.range W,f n := calc
  _ = ∑ _n∈A,c := by simp
  _ ≤ ∑ n∈A,f n := Finset.sum_le_sum h
  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hA (fun n _ _ => hpos n)

/-- Quantitative finite CRT certificate. The first exceptional set controls the
abundance ratio, the second controls the number of independent local roots. -/
theorem quantitative_period {s j T : ℕ} (P : Finset ℕ)
    (hP : ∀ p∈P,p.Prime ∧ 5 ≤ p ∧ ¬p ∣ s-2) (hjp : ∀ p∈P,j ≤ p)
    (hT : 0 < T) (hMass : 6*(Real.log T+1) ≤ ∑ p∈P,1/(p:ℝ)) :
    let W := ∏ p∈P,p
    ∃ A : Finset ℕ,
      (A.card:ℝ) ≤ W*(Real.exp (-(j:ℝ))+Real.exp (-(P.card:ℝ)/12)) ∧
      ∀ r < W, r∉A →
        T*(∏ p∈goodSubset s r P,p) ≤ ∏ p∈goodSubset s r P,(p+1) ∧
        P.card/12 ≤ (goodSubset s r P).card := by
  classical
  let W := ∏ p∈P,p
  let B := (Finset.range W).filter fun r => 1 < (T:ℝ)*periodWeight s P r
  let C := (Finset.range W).filter fun r => (goodSubset s r P).card < P.card/12
  have ht : (0:ℝ) < T := by exact_mod_cast hT
  have hW : 0 < W := Finset.prod_pos (fun p hp => (hP p hp).1.pos)
  have hPP (n : ℕ) : 0 ≤ periodWeight s P n :=
    Finset.prod_nonneg fun p hp => (localWeight_pos _ _ (hP p hp).1.pos _).le
  have hB : (B.card:ℝ) ≤ (W:ℝ)*Real.exp (-(j:ℝ)) := by
    have h := markov B (Finset.filter_subset ..) (fun n => ((T:ℝ)*periodWeight s P n)^j)
      (fun n => pow_nonneg (mul_nonneg ht.le (hPP n)) _) 1
      (fun n hn => one_le_pow₀ (Finset.mem_filter.mp hn).2.le)
    simp_rw [mul_one,mul_pow,← Finset.mul_sum] at h
    have hm := mul_le_mul_of_nonneg_left (period_power_mean P hP hjp)
      (pow_nonneg ht.le j)
    have hpow : (T:ℝ)^j=Real.exp ((j:ℝ)*Real.log T) := by
      rw [Real.exp_nat_mul,Real.exp_log ht]
    have hdec : (j:ℝ)*Real.log T - ((j:ℝ)/6)*(∑ p∈P,1/(p:ℝ)) ≤ -(j:ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_left hMass (Nat.cast_nonneg (α:=ℝ) j)]
    calc
      _ ≤ _ := h.trans hm
      _ = (W:ℝ)*Real.exp ((j:ℝ)*Real.log T - ((j:ℝ)/6)*(∑ p∈P,1/(p:ℝ))) := by
        rw [hpow,sub_eq_add_neg,Real.exp_add]
        ring
      _ ≤ _ := by gcongr
  have hC : (C.card:ℝ) ≤ (W:ℝ)*Real.exp (-(P.card:ℝ)/12) := by
    let z : ℝ := Real.exp (-(P.card:ℝ)/12)
    have hz : 0 < z := Real.exp_pos _
    have hh (n) (hn : n∈C) : z ≤ (1/2:ℝ)^(goodSubset s n P).card := by
      let d := (goodSubset s n P).card
      have hc : d ≤ P.card/12 := (Finset.mem_filter.mp hn).2.le
      have hd : (d:ℝ)*12 ≤ P.card := by exact_mod_cast (Nat.le_of_lt_succ (by omega : d*12 < P.card+1))
      have log2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      have he : (1/2:ℝ)^d=Real.exp (-(d:ℝ)*Real.log 2) := by
        rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
        simp
      change z ≤ (1/2:ℝ)^d
      rw [he]
      apply Real.exp_le_exp.mpr
      nlinarith only [hd,mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (α:=ℝ) d)]
    have hm := markov C (Finset.filter_subset ..) (fun n => (1/2:ℝ)^(goodSubset s n P).card)
      (fun _ => by positivity) z hh
    have hcc := hm.trans (count_mean P hP)
    have hsq : Real.exp (-(P.card:ℝ)/6)=z*z := by
      dsimp [z]; rw [←Real.exp_add]; congr 1; ring
    rw [hsq,←mul_assoc] at hcc
    exact (le_of_mul_le_mul_right hcc hz)
  refine ⟨B∪C,?_,?_⟩
  · have hle : ((B∪C).card:ℝ) ≤ (B.card:ℝ)+C.card := by exact_mod_cast Finset.card_union_le B C
    calc
      _ ≤ _ := hle
      _ ≤ _ := add_le_add hB hC
      _ = _ := by ring
  · intro r hr hgood
    have hnot := Finset.notMem_union.mp hgood
    have hb : (T:ℝ)*periodWeight s P r ≤ 1 := by
      by_contra! hb
      exact hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,hb⟩)
    have hc : P.card/12 ≤ (goodSubset s r P).card := by
      by_contra! hc
      exact hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,hc⟩)
    refine ⟨?_,hc⟩
    rw [periodWeight_eq_ratio P hP,mul_div_assoc'] at hb
    have hd : (0:ℝ) < ((∏ p∈goodSubset s r P,(p+1):ℕ):ℝ) := by
      exact_mod_cast Finset.prod_pos (fun p (_ : p∈goodSubset s r P) => Nat.zero_lt_succ p)
    have h := (div_le_iff₀ hd).mp hb
    rw [one_mul] at h
    exact_mod_cast h
end SomuTran.Density

#print axioms SomuTran.Density.quantitative_period
