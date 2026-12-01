import GapSelbergDenominator

namespace A399669.TupleSieve
open Finset Real A399669.EnergySelberg MathlibNt.SieveTheory.LiuWeight

/-- Interpolation between the dimension-two and dimension-four Euler products. -/
lemma cubic_product : ∃ c : ℝ, 0<c ∧ ∀ Y : ℕ,
    c*(log ((Y:ℝ)+1))^3 ≤ ∏p∈Y.primesLE,(1+3/(p:ℝ)) := by
  obtain ⟨b,hb,h2⟩ := GapSelberg.euler_product_lower
  obtain ⟨d,hd,h4⟩ := EnergySelberg.euler_product_lower
  refine ⟨sqrt (b*d),sqrt_pos.2 (mul_pos hb hd),?_⟩
  intro Y
  let L := log ((Y:ℝ)+1)
  have hL : 0≤L := log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) Y;linarith)
  apply (sq_le_sq₀ (by positivity : (0:ℝ) ≤ Real.sqrt (b*d)*L^3) (prod_nonneg fun _ _ => by positivity)).1
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hb.le hd.le),←prod_pow]
  calc
    _ = (b*L^2)*(d*L^4) := by ring
    _ ≤ (∏p∈Y.primesLE,(1+2/(p:ℝ)))*(∏p∈Y.primesLE,(1+4/(p:ℝ))) :=
      mul_le_mul (h2 Y) (h4 Y) (by positivity) (prod_nonneg fun _ _ => by positivity)
    _ ≤ _ := by
      rw [←prod_mul_distrib]
      apply prod_le_prod (fun p _ => by positivity)
      intro p hp
      simp only [div_eq_mul_inv]
      nlinarith [sq_nonneg ((p:ℝ)⁻¹)]

/-- Uniform dimension-three or dimension-four denominator, including every
bad prime through the explicit product over prime divisors of D. -/
theorem tuple_denominator (k : ℕ) (hk : k=3 ∨ k=4) :
    ∃ c : ℝ, 0<c ∧ ∀ Y : ℕ, 2≤Y → ∀ D : ℕ, 0<D → ∀ S : BoundingSieve,
      (∀p∈Y.primesLE,¬p∣D → p∣S.prodPrimes ∧ (k:ℝ)/p≤S.selbergTerms p) →
      c*(log ((Y:ℝ)+1))^k/(∏p∈D.primeFactors,(1+4/(p:ℝ))) ≤ truncatedSelbergDenominator S (Y^16) := by
  have hprod : ∃ c : ℝ, 0<c ∧ ∀ Y : ℕ,
      c*(log ((Y:ℝ)+1))^k ≤ ∏p∈Y.primesLE,(1+(k:ℝ)/p) := by
    rcases hk with rfl | rfl
    · simpa only [Nat.cast_ofNat] using cubic_product
    · simpa only [Nat.cast_ofNat] using EnergySelberg.euler_product_lower
  obtain ⟨c,hc,hE⟩ := hprod
  refine ⟨c/2,by positivity,?_⟩
  intro Y hY D hD S hS
  let P := Y.primesLE \ D.primeFactors
  let E := Y.primesLE ∩ D.primeFactors
  let g := ∏p∈D.primeFactors,(1+4/(p:ℝ))
  have h4 : (k:ℝ)≤4 := by rcases hk with rfl | rfl <;> norm_num
  have he : ∏p∈E,(1+(k:ℝ)/p) ≤ g := by
    apply (prod_le_prod (s:=E) (g:=fun p : ℕ => 1+4/(p:ℝ)) (fun _ _ => by positivity)
      (fun p _ => add_le_add_right (div_le_div_of_nonneg_right h4 (Nat.cast_nonneg p)) 1)).trans
    exact prod_le_prod_of_subset_of_one_le inter_subset_right (fun _ _ => by positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))
  have hsplit : (∏p∈P,(1+(k:ℝ)/p))*(∏p∈E,(1+(k:ℝ)/p))=∏p∈Y.primesLE,(1+(k:ℝ)/p) := by
    have hset : Y.primesLE \ E=P := by ext x;simp [E,P]
    rw [←hset,prod_sdiff (show E⊆Y.primesLE from inter_subset_left)]
  have hg : 0<g := prod_pos fun p _ => by positivity
  have hfull := (hE Y).trans (hsplit.ge.trans (mul_le_mul_of_nonneg_left he (prod_nonneg fun _ _ => by positivity)))
  have hok (p) (hp : p∈P) : p.Prime ∧ p∣S.prodPrimes ∧ (k:ℝ)/p≤S.selbergTerms p := by
    obtain ⟨hy,hex⟩ := mem_sdiff.1 hp
    have pl := (Nat.mem_primesLE.1 hy).2
    exact ⟨pl,hS p hy (fun hd => hex (Nat.mem_primeFactors.2 ⟨pl,hd,hD.ne'⟩))⟩
  calc
    _ ≤ (∏p∈P,(1+(k:ℝ)/p))/2 := by rw [div_le_iff₀ hg];linarith
    _ ≤ ∑ s∈truncatedSubsets P (Y^16),∏p∈s,(k:ℝ)/p :=
      half_product Y hY P sdiff_subset _ (fun _ => by positivity)
        (fun p _ => div_le_div_of_nonneg_right h4 (by positivity))
    _ ≤ ∑ s∈truncatedSubsets P (Y^16),∏p∈s,S.selbergTerms p :=
      sum_le_sum fun s hs => prod_le_prod (fun p _ => by positivity)
        (fun p hp => (hok p (mem_powerset.1 (mem_filter.1 hs).1 hp)).2.2)
    _ ≤ _ := GapSelberg.subsets_le_denominator P _ S (fun p hp => ⟨(hok p hp).1,(hok p hp).2.1⟩)

end A399669.TupleSieve
#print axioms A399669.TupleSieve.tuple_denominator
