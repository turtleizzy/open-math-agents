import FiniteProgression

/-!
# Endpoint certificates for the finite Goldbach progression estimate

At fixed modulus and residue the unrestricted prime sum is monotone in its
endpoint. Two packed histograms therefore bound every intermediate prime sum.
The official prime-divisor correction accounts for the coprimality filter.
-/

namespace GoldbachFinite
open Finset
open OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1

/-- High digits encode the dyadic logarithm index, low digits the prime count. -/
def primeTag (p : ℕ) : ℕ := if p.Prime then logIndex p * packBase + 1 else 0

/-- Packed sum through the inclusive endpoint `P`, for one residue modulo `d`. -/
def histSum (P d a : ℕ) : ℕ :=
  ∑ p ∈ (range (P+1)).filter (fun p => p%d=a), primeTag p

private def residuePrimes (P d a : ℕ) : Finset ℕ :=
  ((range (P+1)).filter (fun p => p%d=a)).filter Nat.Prime

private noncomputable def residueTheta (P d a : ℕ) : ℝ :=
  ∑ p ∈ residuePrimes P d a, Real.log p

private theorem residueTheta_mono {P Q : ℕ} (h : P ≤ Q) (d a : ℕ) :
    residueTheta P d a ≤ residueTheta Q d a := by
  apply sum_le_sum_of_subset_of_nonneg
  · exact filter_subset_filter _ (filter_subset_filter _ (range_mono (by omega)))
  · intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)

private theorem hist_bounds {P : ℕ} (hP : P ≤ 1000000) (d a : ℕ) :
    6931*((histSum P d a / packBase : ℕ):ℝ) ≤ scale*residueTheta P d a ∧
    scale*residueTheta P d a ≤
      6932*(((histSum P d a / packBase : ℕ):ℝ) + (histSum P d a % packBase : ℕ)) := by
  let S := residuePrimes P d a
  let J := ∑ p ∈ S, logIndex p
  have hcard : S.card < packBase := by
    have hs : S ⊆ range (P+1) := (filter_subset ..).trans (filter_subset ..)
    have h := card_le_card hs
    rw [card_range] at h
    dsimp [packBase]
    omega
  have he : histSum P d a = J*packBase+S.card := by
    unfold histSum primeTag
    rw [← sum_filter, sum_add_distrib, ← sum_mul]
    simp [J,S,residuePrimes]
  have hdiv : histSum P d a / packBase = J := by
    rw [he, Nat.mul_comm J, Nat.mul_add_div (by decide : 0 < packBase),
      Nat.div_eq_of_lt hcard, add_zero]
  have hmod : histSum P d a % packBase = S.card := by simp [he,Nat.mod_eq_of_lt hcard]
  rw [hdiv,hmod]
  change 6931*(J:ℝ) ≤ scale*(∑ p ∈ S, Real.log p) ∧
    scale*(∑ p ∈ S, Real.log p) ≤ 6932*((J:ℝ)+S.card)
  dsimp [J]
  rw [Nat.cast_sum, mul_sum, mul_sum]
  constructor
  · exact sum_le_sum (fun p hp => by simpa [logLo] using (log_bounds (mem_filter.mp hp).2.pos).1)
  · have hh : (∑ p ∈ S, ((logIndex p:ℝ)+1)) = (∑ p ∈ S, (logIndex p:ℝ)) + S.card := by
      simp [sum_add_distrib]
    rw [← hh, mul_sum]
    exact sum_le_sum (fun p hp => by simpa [logHi] using (log_bounds (mem_filter.mp hp).2.pos).2)

private theorem prime_sum_eq_residueTheta (n d : ℕ) :
    (∑ p ∈ (Icc 1 (n-2)).filter (fun p => p.Prime ∧ d ∣ n-p), Real.log p) =
      residueTheta (n-2) d (n%d) := by
  unfold residueTheta
  congr 1
  apply Finset.ext
  intro p
  simp only [residuePrimes, mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨_, hp⟩, hpr, hd⟩
    exact ⟨⟨by omega, (Nat.modEq_iff_dvd' (by omega : p ≤ n)).2 hd⟩, hpr⟩
  · rintro ⟨⟨hp, hm⟩, hpr⟩
    exact ⟨⟨hpr.one_le, by omega⟩, hpr, (Nat.modEq_iff_dvd' (by omega : p ≤ n)).1 hm⟩

private theorem window_row_bound {L n U d M : ℕ} (hn4 : 4 ≤ n) (he : Even n)
    (hL : L ≤ n) (hnU : n ≤ U) (hU : U ≤ 1000000) (hd : 2 ≤ d)
    (hlo : U*scale + d.totient*logHi U ≤
      d.totient*(6931*(histSum (L-2) d (n%d)/packBase) + M))
    (hhi : d.totient*(6932*(histSum (U-2) d (n%d)/packBase +
      histSum (U-2) d (n%d)%packBase)) ≤ L*scale + d.totient*M) :
    scale*|(∑ p ∈ candidates n d, Real.log p) - n/(d.totient:ℝ)| ≤ M := by
  let a := n%d
  let A := histSum (L-2) d a
  let Z := histSum (U-2) d a
  let S : ℝ := ∑ p ∈ candidates n d, Real.log p
  let E : ℝ := ∑ p ∈ n.primeFactors.filter (fun p => d ∣ n-p), Real.log p
  have hsplit : residueTheta (n-2) d a = S + E := by
    rw [← prime_sum_eq_residueTheta]
    exact theta_split hn4 he d
  have hscale : 0 ≤ (scale:ℝ) := Nat.cast_nonneg _
  have hEpos : 0 ≤ E := sum_nonneg (fun p hp => Real.log_nonneg (by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_le))
  have hElog : (scale:ℝ)*E ≤ logHi U := calc
    _ ≤ scale * Real.log n := mul_le_mul_of_nonneg_left (correction_le_log (by omega) d) hscale
    _ ≤ scale * Real.log U := mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast (by omega : 0<n)) (by exact_mod_cast hnU)) hscale
    _ ≤ _ := (log_bounds (by omega)).2
  have hlow := (hist_bounds (P:=L-2) (by omega) d a).1.trans
    (mul_le_mul_of_nonneg_left (residueTheta_mono (show L-2 ≤ n-2 by omega) d a) hscale)
  have hupp := (mul_le_mul_of_nonneg_left (residueTheta_mono (show n-2 ≤ U-2 by omega) d a)
    hscale).trans (hist_bounds (P:=U-2) (by omega) d a).2
  rw [hsplit, mul_add] at hlow hupp
  have hlogLo : 6931*((A/packBase : ℕ):ℝ) - logHi U ≤ scale*S := by linarith
  have hlogHi : scale*S ≤ 6932*(((Z/packBase : ℕ):ℝ) + (Z%packBase : ℕ)) := by
    linarith [mul_nonneg hscale hEpos]
  have hbLo : (U:ℝ)*scale + d.totient*logHi U ≤
      (d.totient:ℝ)*(6931*((A/packBase:ℕ):ℝ)+M) := by exact_mod_cast hlo
  have hbHi : (d.totient:ℝ)*(6932*(((Z/packBase:ℕ):ℝ)+(Z%packBase:ℕ))) ≤
      (L:ℝ)*scale + d.totient*M := by exact_mod_cast hhi
  have hφ : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<d)
  have hLc : (L:ℝ) ≤ n := by exact_mod_cast hL
  have hUc : (n:ℝ) ≤ U := by exact_mod_cast hnU
  change scale * |S - n/(d.totient:ℝ)| ≤ M
  rw [← abs_of_nonneg hscale, ← abs_mul, abs_le]
  have heq : ((n:ℝ)/d.totient)*d.totient = n := div_mul_cancel₀ _ hφ.ne'
  constructor
  · apply le_of_mul_le_mul_right (a := (d.totient:ℝ)) _ hφ
    nlinarith [mul_le_mul_of_nonneg_left hlogLo hφ.le, mul_le_mul_of_nonneg_right hUc hscale,
      congrArg (fun x => x*(scale:ℝ)) heq]
  · apply le_of_mul_le_mul_right (a := (d.totient:ℝ)) _ hφ
    nlinarith [mul_le_mul_of_nonneg_left hlogHi hφ.le, mul_le_mul_of_nonneg_right hLc hscale,
      congrArg (fun x => x*(scale:ℝ)) heq]

/-- Integer certificate for one input in a whole window with shared endpoint histograms. -/
theorem finite_window_certify {L n U : ℕ} (hn4 : 4 ≤ n) (he : Even n)
    (hL : L ≤ n) (hnU : n ≤ U) (hU : U ≤ 1000000) (M : ℕ → ℕ → ℕ)
    (hb : ∀ d ∈ active n,
      let A := histSum (L-2) d (n%d)
      let Z := histSum (U-2) d (n%d)
      U*scale + d.totient*logHi U ≤ d.totient*(6931*(A/packBase) + M d (n%d)) ∧
      d.totient*(6932*(Z/packBase + Z%packBase)) ≤ L*scale + d.totient*M d (n%d))
    (hs : 5*(∑ d ∈ active n, logHi d * M d (n%d)) ≤ n*scale^2) :
    filteredWeight n ≤ (1/5:ℝ)*n := by
  have hSpos : (0:ℝ) < (scale:ℝ)^2 := by norm_num [scale]
  apply le_of_mul_le_mul_right (a := (scale:ℝ)^2) _ hSpos
  rw [filtered_weight_active, sum_mul]
  calc
    _ ≤ ∑ d ∈ active n, ((logHi d:ℝ)*M d (n%d)) := by
      apply sum_le_sum
      intro d hd
      have hd2 := (mem_filter.mp hd).2.2.1
      have hr := window_row_bound hn4 he hL hnU hU hd2 (hb d hd).1 (hb d hd).2
      have hl := (log_bounds (by omega : 0<d)).2
      have hprod := mul_le_mul hl hr (mul_nonneg (by positivity) (abs_nonneg _)) (by positivity)
      calc
        _ = ((scale:ℝ)*Real.log d) * (scale * |(∑ p ∈ candidates n d, Real.log p) - n/(d.totient:ℝ)|) := by ring
        _ ≤ _ := hprod
    _ ≤ _ := by
      have h : (5:ℝ)*(∑ d ∈ active n, ((logHi d:ℝ)*M d (n%d))) ≤ (n:ℝ)*scale^2 := by exact_mod_cast hs
      linarith

end GoldbachFinite

#print axioms GoldbachFinite.finite_window_certify
