import Dec30QCDrawMenu

/-! Every row works at powerful moduli, and one row works along every fixed geometric progression. -/
namespace ThreeCubesResearch.QC

open Stride FX.Mesh

namespace Draw

open Finset

variable {m : ℤ} {M q k : ℕ} {β σ C : ℝ} {T : Fin M → ℕ → Vec}

theorem Family.each (h : Family m M β σ C T) (hQ : 0 < q)
    (e : (rad q:ℝ) ≤ (q:ℝ)^σ) : ∀ i, Guard C β q (T i q) := by
  intro i
  obtain ⟨j,hj,v⟩ := h.any hQ {i} (singleton_nonempty i) (by simpa using e)
  rwa [← mem_singleton.mp hj]

theorem Family.powerful (h : Family m M β σ C T) (hQ : 0 < q)
    (hk : 1 ≤ (k:ℝ)*σ) (d : (rad q)^k ∣ q) : ∀ i, Guard C β q (T i q) := by
  have kp : k ≠ 0 := by intro z; norm_num [z] at hk
  have p : 0 < (q:ℝ) := by positivity
  apply h.each hQ
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) kp).mp
  calc
    _ ≤ (q:ℝ) := by exact_mod_cast Nat.le_of_dvd hQ d
    _ = (q:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ (q:ℝ)^((k:ℝ)*σ) := Real.rpow_le_rpow_of_exponent_le (one hQ) hk
    _ = _ := by rw [mul_comm,Real.rpow_mul_natCast p.le]

theorem Family.smooth_tail (h : Family m M β σ C T) {R : ℕ} (hR : 0 < R) (hs : 0 < σ) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → 0 < q →
      rad q ∣ R → ∀ i, Guard C β q (T i q) := by
  obtain ⟨N,t⟩ := exists_nat_ge ((R:ℝ)^(σ⁻¹))
  refine ⟨N,fun q g p f => h.each p ?_⟩
  have e := Real.rpow_le_rpow (by positivity) (t.trans (Nat.cast_le.mpr g)) hs.le
  rw [Real.rpow_inv_rpow (by positivity) hs.ne'] at e
  exact (Nat.cast_le.mpr (Nat.le_of_dvd hR f)).trans e

theorem Family.powers (h : Family m M β σ C T) (p : 0 < M)
    (k : 1 ≤ (M:ℝ)*σ) (hq : 0 < q) :
    ∃ i, ∀ j : ℕ, 0 < j → Guard C β (q^j) (T i (q^j)) := by
  by_contra! n
  choose e hp b using n
  let I : Finset (Fin M) := univ
  let d := ∑ i, e i
  have u := h.gap I ⟨⟨0,p⟩,mem_univ _⟩ (fun i => q^(e i))
    (fun i _ => ⟨by positivity,b i⟩)
  have a : M ≤ d := by
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using
      (sum_le_sum (s:=univ) (f:=fun _ : Fin M => 1) (g:=e) fun i _ => hp i)
  have z : rad (q^d) ≤ q := by
    apply Nat.le_of_dvd hq
    apply (Nat.prod_primeFactors_dvd_iff hq.ne').mpr
    intro r er
    obtain ⟨pr,t,_⟩ := Nat.mem_primeFactors.mp er
    exact Nat.mem_primeFactors.mpr ⟨pr,pr.dvd_of_dvd_pow t,hq.ne'⟩
  unfold Gap I at u
  rw [prod_pow_eq_pow_sum,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity)] at u
  have t : 0 < σ := pos_of_mul_pos_right (by linarith : 0 < (M:ℝ)*σ) (by positivity)
  exact u.not_ge ((Nat.cast_le.mpr z).trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (one hq)
      (k.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a) t.le))))

#print axioms Family.each
#print axioms Family.powerful
#print axioms Family.smooth_tail
#print axioms Family.powers

end Draw

end ThreeCubesResearch.QC
