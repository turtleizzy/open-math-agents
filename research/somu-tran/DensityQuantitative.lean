import DensityExceptional
import DensityPrimeWindow
import DensityRate

namespace SomuTran.Density
open Filter Topology

/-- Count indices below X with fewer than t distinct ordinary representations. -/
noncomputable def sparseCount (s X : ℕ) (t : ℝ) : ℝ :=
  (propCount (fun n => ((practicalIndices s n).card:ℝ) < t) X : ℕ)

private lemma sparse_mono (s X : ℕ) : Monotone (sparseCount s X) := by
  classical
  intro a b hab
  unfold sparseCount
  apply Nat.cast_le.mpr
  rw [propCount_eq,propCount_eq]
  exact Finset.card_le_card fun n hn => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hn).1,lt_of_lt_of_le (Finset.mem_filter.mp hn).2 hab⟩

private lemma prime_product_le {y : ℕ} (P : Finset ℕ)
    (hP : ∀ p∈P,p.Prime ∧ p≤y) : (∏ p∈P,p) ≤ 4^y := by
  classical
  apply le_trans _ (primorial_le_four_pow y)
  unfold primorial
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (hP p hp).2; omega),(hP p hp).1⟩
  · intro p hp _; exact (Finset.mem_filter.mp hp).2.one_le

private lemma cubic_le_exp {y : ℕ} (hy : 10 ≤ y) : y^3 ≤ 2^y := by
  induction y,hy using Nat.le_induction with
  | base => decide
  | succ y hy ih =>
    rw [pow_succ 2]
    have h1 := Nat.mul_le_mul_right (y^2) hy
    have h2 := Nat.mul_le_mul_right y hy
    nlinarith only [h1,h2,ih,hy]

private lemma initial_cutoff {y s X : ℕ} (hy : 18*s+10 ≤ y) (hX : 1024^y ≤ X) :
    ((2*s*(3*y*4^y)^2+1:ℕ):ℝ) ≤ Real.sqrt X := by
  have h1 : 18*s*y^2+1 ≤ y^3 := by
    have h := Nat.mul_le_mul_right (y^2) (by omega : 18*s+1 ≤ y)
    have h' : 1 ≤ y^2 := Nat.one_le_pow _ _ (by omega)
    nlinarith only [h,h']
  have h2 : 18*s*y^2+1 ≤ 2^y := h1.trans (cubic_le_exp (by omega))
  have h3 : 2*s*(3*y*4^y)^2+1 ≤ 32^y := by
    have hmul := Nat.mul_le_mul_right (16^y) h2
    have hp : (4^y)^2=16^y := by rw [← pow_mul, Nat.mul_comm y 2,pow_mul]; rfl
    have hp' : 2^y*16^y=32^y  := by rw [←mul_pow]; rfl
    have hunit : 1 ≤ 16^y := Nat.one_le_pow _ _ (by decide)
    rw [hp'] at hmul
    rw [mul_pow,hp]
    nlinarith only [hmul,hunit]
  have h32 : (32^y)^2 = 1024^y := by rw [←pow_mul,Nat.mul_comm y 2,pow_mul]; rfl
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  exact_mod_cast (Nat.pow_le_pow_left h3 2).trans (h32.le.trans hX)

private lemma large_card_window (K : ℕ) (hK : 2 ≤ K) :
    ∀ᶠ j : ℕ in atTop, (12:ℝ)*j ≤ ((j^K:ℕ):ℝ)/(8*Real.log ((j^K:ℕ):ℝ)) := by
  have hKpos : (0:ℝ) < K := by exact_mod_cast (by omega : 0<K)
  have hL := Real.isLittleO_log_id_atTop.bound (show 0 < 1/(96*(K:ℝ)) by positivity)
  have ht : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hL,eventually_ge_atTop 2] with j hj hj2
  have hj' : (1:ℝ) < j := by exact_mod_cast (by omega : 1<j)
  have hlog := Real.log_pos hj'
  simp only [Real.norm_eq_abs,abs_of_pos hlog,id_eq,abs_of_pos (by linarith : 0<(j:ℝ))] at hj
  have h1 : 96*(K:ℝ)*Real.log j ≤ j := by
    have h := (mul_le_mul_of_nonneg_left hj (show 0 ≤ 96*(K:ℝ) by positivity))
    field_simp at h
    linarith
  have h2 : (j:ℝ)^2 ≤ (j:ℝ)^K := pow_le_pow_right₀ hj'.le hK
  push_cast
  rw [Real.log_pow,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) j),h2]

private lemma sparse_window {s K : ℕ} (hs : 4 ≤ s) (h0 : s%12 ≠ 0) (h4 : s%12 ≠ 4)
    (hK : 2 ≤ K)
    (hprimes : ∀ᶠ j : ℕ in atTop,
      6*(Real.log ((18*s:ℕ):ℝ)+1) ≤ ∑ p∈(Finset.Ioc j (j^K)).filter Nat.Prime,1/(p:ℝ) ∧
      ((j^K:ℕ):ℝ)/(8*Real.log ((j^K:ℕ):ℝ)) ≤ (((Finset.Ioc j (j^K)).filter Nat.Prime).card:ℝ)) :
    ∀ᶠ j : ℕ in atTop, ∀ X : ℕ, 1024^(j^K) ≤ X →
      sparseCount s X ((2:ℝ)^⌊((j^K:ℕ):ℝ)/(8*Real.log ((j^K:ℕ):ℝ))/12⌋₊) ≤
        (X:ℝ)*4*Real.exp (-(j:ℝ)) + Real.sqrt X := by
  classical
  filter_upwards [hprimes,large_card_window K hK,eventually_ge_atTop (18*s+10)] with j hj hcj hj0
  intro X hX
  let y := j^K
  let P := (Finset.Ioc j y).filter Nat.Prime
  let W := ∏ p∈P,p
  have hY : j ≤ y := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<j) (by omega : 1≤K)
  have hmem (p : ℕ) (hp : p∈P) : j < p ∧ p ≤ y ∧ p.Prime := by
    have h := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_Ioc.mp h.1).1,(Finset.mem_Ioc.mp h.1).2,h.2⟩
  have helig (p : ℕ) (hp : p∈P) : p.Prime ∧ 5 ≤ p ∧ ¬p ∣ s-2 := by
    obtain ⟨hj,_,hp⟩ := hmem p hp
    exact ⟨hp,by omega,fun h => (by omega : ¬ p ≤ s-2) (Nat.le_of_dvd (by omega) h)⟩
  have hW : 0 < W := Finset.prod_pos fun p hp => (helig p hp).1.pos
  have hW4 : W ≤ 4^y := prime_product_le P fun p hp => ⟨(hmem p hp).2.2,(hmem p hp).2.1⟩
  obtain ⟨A,hA,hgood⟩ := quantitative_period P helig (fun p hp => (hmem p hp).1.le)
    (show 0<18*s by omega) hj.1
  let k := ⌊(y:ℝ)/(8*Real.log (y:ℝ))/12⌋₊
  have hc : (12:ℝ)*j ≤ P.card := hcj.trans hj.2
  have hdec := Real.exp_le_exp.mpr (by linarith : -(P.card:ℝ)/12 ≤ -(j:ℝ))
  have hA' : (A.card:ℝ) ≤ (W:ℝ)*(2*Real.exp (-(j:ℝ))) := by
    exact hA.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  let B := 2*s*(3*y*4^y)^2+1
  have hB : (B:ℝ) ≤ Real.sqrt X := initial_cutoff (by omega) hX
  have hr (n : ℕ) (hn : B≤n) (hnA : n%W∉A) :
      ((2:ℝ)^k) ≤ (practicalIndices s n).card := by
    obtain ⟨hab,hm⟩ := hgood (n%W) (Nat.mod_lt n hW) hnA
    have hper := goodSubset_periodic (s:=s) (n:=n) (W:=W) (P:=P)
      (fun p hp => Finset.dvd_prod_of_mem id hp)
    rw [hper] at hab hm
    let Q := goodSubset s n P
    have hQ (p : ℕ) (hp : p∈Q) : Good s n p ∧ p≤y :=
      ⟨(mem_goodSubset.mp hp).2,(hmem p (mem_goodSubset.mp hp).1).2.1⟩
    have hQ4 := prime_product_le Q fun p hp => ⟨(hQ p hp).1.1,(hQ p hp).2⟩
    have hbot : 2*s*(3*y*∏ p∈Q,p)^2 < n := by
      apply lt_of_le_of_lt (show 2*s*(3*y*∏ p∈Q,p)^2 ≤ 2*s*(3*y*4^y)^2 by gcongr)
      exact Nat.lt_of_succ_le hn
    have hh := practical_tail hs h0 h4 (by omega : 1≤y) Q hQ hbot hab
    have hk : k ≤ P.card/12 := by
      have ht : k ≤ ⌊(P.card:ℝ)/12⌋₊ := Nat.floor_mono (by linarith [hj.2])
      have hf := Nat.floor_le (show (0:ℝ) ≤ (P.card:ℝ)/12 by positivity)
      have ht' : (k:ℝ) ≤ ⌊(P.card:ℝ)/12⌋₊ := by exact_mod_cast ht
      apply (Nat.le_div_iff_mul_le (by decide : 0<12)).mpr
      exact_mod_cast (by linarith : (k:ℝ)*12 ≤ (P.card:ℝ))
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (hk.trans hm)).trans hh
  have hb := periodic_exception_bound A hr X
  have hb' : sparseCount s X ((2:ℝ)^k) ≤ (B:ℝ)+(X/W+1:ℕ)*A.card := by
    unfold sparseCount
    simp only [not_le] at hb
    exact_mod_cast hb
  have hwle : W ≤ X := hW4.trans ((Nat.pow_le_pow_left (by decide : 4≤1024) y).trans hX)
  have hqw : (X/W+1)*W ≤ 2*X := by
    have := Nat.div_mul_le_self X W; nlinarith only [this,hwle]
  have hqw' : ((X/W+1:ℕ):ℝ)*(W:ℝ) ≤ 2*X := by exact_mod_cast hqw
  have hprod := mul_le_mul_of_nonneg_left hA' (Nat.cast_nonneg (α:=ℝ) (X/W+1))
  have htotal := mul_le_mul_of_nonneg_right hqw' (show 0 ≤ 2*Real.exp (-(j:ℝ)) by positivity)
  change sparseCount s X ((2:ℝ)^k) ≤ _
  nlinarith only [hb',hB,hprod,htotal]

/-- Stretched-exponential exceptional bound and a growing representation
multiplicity in the admissible families of Somu and Tran's Conjecture 13. -/
theorem quantitative_multiplicity {s : ℕ} (hs : 4 ≤ s) (h0 : s%12 ≠ 0) (h4 : s%12 ≠ 4) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop,
      sparseCount s X (Real.exp ((1/10000)*Real.log X/Real.log (Real.log X))) ≤
        5*(X:ℝ)*Real.exp (-((Real.log X)^η)) := by
  obtain ⟨K,hK,hpr⟩ := exists_prime_power_window (6*(Real.log ((18*s:ℕ):ℝ)+1))
  exact ⟨1/(2*(K:ℝ)),by positivity,
    power_window_rate_transfer hK (sparseCount s) (sparse_mono s) (sparse_window hs h0 h4 hK hpr)⟩
end SomuTran.Density

#print axioms SomuTran.Density.quantitative_multiplicity
