import Dec30QCDrawCharge

/-! The radical condition bounds the number of bad indices by the size of their combined prime support. -/
namespace ThreeCubesResearch.QC

namespace Draw

open Finset

variable {M : ℕ} {σ : ℝ} {J : Finset (Fin M)} {q : Fin M → ℕ}

theorem support_union (h : ∀ i ∈ J, 0 < q i) :
    (∏ i ∈ J, q i).primeFactors = J.biUnion fun i => (q i).primeFactors := by
  have t : 0 < ∏ i ∈ J, q i := prod_pos h
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero t.ne',mem_biUnion]
  constructor
  · rintro ⟨r,d⟩
    obtain ⟨i,hj,e⟩ := (r.prime.dvd_finsetProd_iff q).mp d
    exact ⟨i,hj,Nat.mem_primeFactors.mpr ⟨r,e,(h i hj).ne'⟩⟩
  rintro ⟨i,hj,e⟩
  obtain ⟨r,d,_⟩ := Nat.mem_primeFactors.mp e
  exact ⟨r,dvd_trans d (dvd_prod_of_mem q hj)⟩

theorem log_gap (h : ∀ i ∈ J, 0 < q i) (e : Gap σ J q) :
    ∑ i ∈ J, σ*Real.log (q i) <
      ∑ p ∈ J.biUnion (fun i => (q i).primeFactors), Real.log p := by
  let n := ∏ i ∈ J, q i
  have t : 0 < n := prod_pos h
  have a : (n:ℝ)^σ < rad n := e
  have f := Real.log_lt_log (by positivity) a
  rw [Real.log_rpow (by positivity)] at f
  unfold n at f
  rw [Nat.cast_prod,Real.log_prod (fun i hi => by exact_mod_cast (h i hi).ne'),
    mul_sum,rad,Nat.cast_prod,Real.log_prod (fun p hp => by
      exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero),support_union h] at f
  exact f

theorem log_prime {p n : ℕ} (h : p ∈ n.primeFactors) :
    0 < Real.log p ∧ Real.log p ≤ Real.log n := by
  obtain ⟨pr,d,hp⟩ := Nat.mem_primeFactors.mp h
  have t := pr.pos
  exact ⟨Real.log_pos (by exact_mod_cast pr.one_lt),
    Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hp) d))⟩

theorem gap_support (hi : J.Nonempty) (hq : ∀ i ∈ J, 0 < q i)
    (h : ∀ I ⊆ J, I.Nonempty → Gap σ I q) :
    (J.card:ℝ)*σ < ((J.biUnion fun i => (q i).primeFactors).card:ℝ) := by
  let S := fun i => (q i).primeFactors
  let w := fun i => (Real.log (q i))⁻¹
  let z := fun p : ℕ => (Real.log p)⁻¹
  have a (i) (e : i ∈ J) : 0 < Real.log (q i) := by
    have b := h {i} (singleton_subset_iff.mpr e) (singleton_nonempty i)
    have f : 1 < q i := by
      have p := hq i e
      by_contra! n
      have g : q i=1 := by omega
      simp [Gap,rad,g] at b
    exact Real.log_pos (by exact_mod_cast f)
  have c := weighted_cover S (fun i => σ*Real.log (q i)) (fun p => Real.log p)
    (fun i p f => (log_prime f).1.le) J
    (fun I d g => log_gap (fun i e => hq i (d e)) (h I d g)) w z
    (fun i e => inv_nonneg.mpr (a i e).le)
    (fun i _ p e => by
      simpa only [one_div] using one_div_le_one_div_of_le (log_prime e).1 (log_prime e).2)
  have d := c.2 hi (fun i e => inv_pos.mpr (a i e))
  have first : ∑ i ∈ J, σ*Real.log (q i)*w i = (J.card:ℝ)*σ := by
    rw [sum_congr rfl (show ∀ i ∈ J, σ*Real.log (q i)*w i = σ from
      fun i e => by unfold w; rw [mul_assoc,mul_inv_cancel₀ (a i e).ne',mul_one]),
      sum_const,nsmul_eq_mul]
  have last : ∑ p ∈ J.biUnion S, Real.log p*z p = ((J.biUnion S).card:ℝ) := by
    apply sum_eq_card_nsmul (b:=1) (fun p e => ?_) |>.trans
    · simp
    obtain ⟨i,_,ep⟩ := mem_biUnion.mp e
    exact mul_inv_cancel₀ (log_prime ep).1.ne'
  rw [first,last] at d
  exact d

#print axioms gap_support

end Draw

end ThreeCubesResearch.QC
