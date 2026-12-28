import Dec28SiftSplit

/-! The interval discrepancy costs a factor of at most seven for each prime. -/
namespace ThreeCubesResearch.IntervalSift

open Finset

theorem subtract_error {ι : Type} {T : Finset ι} {x y : ℕ} {f : ι → ℕ}
    {a b E : ℚ} (he : 0≤E) (hT : T.card≤6)
    (eq : x + ∑ i ∈ T, f i = y) (h : |(y:ℚ)-a| ≤ E)
    (g : ∀ i ∈ T, |(f i:ℚ)-b| ≤ E) :
    |(x:ℚ)-(a-T.card*b)| ≤ E*7 := by
  have e : (x:ℚ)+(∑ i ∈ T,(f i:ℚ))=y := by exact_mod_cast eq
  have d : |∑ i ∈ T, ((f i:ℚ)-b)| ≤ (T.card:ℚ)*E := by
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum g).trans (by simp))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at d
  have bnd := mul_le_mul_of_nonneg_right (show (T.card:ℚ)≤6 by exact_mod_cast hT) he
  rw [abs_le] at h d ⊢
  constructor <;> linarith

#print axioms subtract_error

variable {F : Forbidden} {s : Finset ℕ} {a b m : ℤ}

def Valid (F : Forbidden) (s : Finset ℕ) :=
  ∀ p ∈ s, p.Prime ∧ 7<p ∧ (F p).card≤6

def weight (F : Forbidden) (s : Finset ℕ) := ∏ p ∈ s, (1-(F p).card/(p:ℚ))

theorem estimate (ab : a≤b) (v : Valid F s) (hm : 0<m)
    (c : ∀ p ∈ s, IsCoprime m (p:ℤ)) (t : ℤ) :
    |((box F s a b m t).card:ℚ)-((b:ℚ)-a)/m*weight F s| ≤ 7^s.card := by
  induction s using Finset.induction_on generalizing m t with
  | empty =>
    have e : box F ∅ a b m t=(Ico a b).filter (fun x => x ≡ t [ZMOD m]) := by
      ext x
      simp only [box,mem_filter]
      simp [Safe]
    rw [e]
    simpa [weight,HBMTranslatedDiscrepancy.residueCount] using
      HBMTranslatedDiscrepancy.residue_error ab hm t
  | @insert p s np ih =>
    obtain ⟨pp,_,cp⟩ := v p (mem_insert_self ..)
    have u : Valid F s := fun q h => v q (mem_insert_of_mem h)
    have d : ∀ q ∈ s, IsCoprime m (q:ℤ) := fun q h => c q (mem_insert_of_mem h)
    have g : ∀ q ∈ s, IsCoprime (m*p) (q:ℤ) := by
      intro q hq
      apply (d q hq).mul_left
      apply Nat.isCoprime_iff_coprime.mpr
      exact pp.coprime_iff_not_dvd.mpr fun e =>
        np (((Nat.prime_dvd_prime_iff_eq pp (u q hq).1).mp e).symm ▸ hq)
    obtain ⟨j,e⟩ := split pp (c p (mem_insert_self ..)) F s a b t
    have pos := pp.pos
    have z := subtract_error (by positivity) cp e (ih u hm d t)
      (fun i _ => ih u (by positivity) g (j i))
    rw [card_insert_of_notMem np,pow_succ,weight,prod_insert np,← weight]
    rw [show ((b:ℚ)-a)/m*((1-(F p).card/(p:ℚ))*weight F s) =
      ((b:ℚ)-a)/m*weight F s-(F p).card*(((b:ℚ)-a)/↑(m*(p:ℤ))*weight F s) by
        push_cast;rw [div_mul_eq_div_div];ring]
    exact z

#print axioms estimate

end ThreeCubesResearch.IntervalSift
