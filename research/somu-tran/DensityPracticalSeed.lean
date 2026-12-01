import DensityTail

namespace SomuTran.Density

/-- A sufficiently large practical number has a bounded practical divisor whose divisor
sum admits the prescribed prime as its next factor. The divisor is coprime to that prime. -/
theorem bounded_practical_seed {ℓ m : ℕ} (hp : ℓ.Prime) (hm : ℓ-1 ≤ m) (hpr : Nat.IsPractical m) :
    ∃ c : ℕ, 0 < c ∧ c ≤ (ℓ-1)^2 ∧ c ∣ m ∧ c.Coprime ℓ ∧ Nat.IsPractical c ∧
      ℓ ≤ (∑ d ∈ c.divisors,d)+1 := by
  classical
  have hp2 := hp.two_le
  have hm0 : 0 < m := by omega
  let C := m.divisors.filter fun c => c ≤ (ℓ-1)^2 ∧ c.Coprime ℓ ∧ Nat.IsPractical c
  have hone : Nat.IsPractical 1 := by
    simpa using A373687.practical_dyadic (a:=0) (t:=1) (by decide) (by decide)
  have hsquare : 1 ≤ (ℓ-1)^2 := pow_pos (by omega : 0 < ℓ-1) 2
  have hmem : 1 ∈ C := Finset.mem_filter.2 ⟨Nat.one_mem_divisors.2 hm0.ne',
    hsquare,Nat.coprime_one_left _,hone⟩
  let c := C.max' ⟨1,hmem⟩
  have hcm : c∈C := Finset.max'_mem ..
  obtain ⟨hcd,hsize,hcop,hpc⟩ := Finset.mem_filter.1 hcm
  have hc0 := Nat.pos_of_mem_divisors hcd
  have hdiv := Nat.dvd_of_mem_divisors hcd
  refine ⟨c,hc0,hsize,hdiv,hcop,hpc,?_⟩
  by_contra! hlow
  let sig := ∑ d ∈ c.divisors,d
  change sig+1 < ℓ at hlow
  have hself : c ≤ sig := Finset.single_le_sum (f:=fun d : ℕ => d) (fun d _ => Nat.zero_le d)
    (Nat.mem_divisors.2 ⟨dvd_rfl,hc0.ne'⟩)
  obtain ⟨S,hS,hsum⟩ := hpr (sig+1) (by omega)
  obtain ⟨d,hd,hnc⟩ : ∃ d∈S, ¬d ∣ c := by
    by_contra! hall
    have hsub : S ⊆ c.divisors := fun d hd => Nat.mem_divisors.2 ⟨hall d hd,hc0.ne'⟩
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i:ℕ=>i) hsub (by simp)
    change (∑ i ∈ S,i) ≤ sig at hh
    omega
  have hdvd := Nat.dvd_of_mem_divisors (hS hd)
  have hd0 := Nat.pos_of_mem_divisors (hS hd)
  have hle : d ≤ sig+1 := hsum ▸ Finset.single_le_sum (f:=fun i:ℕ=>i) (fun i _ => Nat.zero_le i) hd
  obtain ⟨v,hv⟩ := Nat.dvd_lcm_left c d
  have hlcm : 0 < c.lcm d := Nat.lcm_pos hc0 hd0
  have hv0 : 0 < v := by cases v with | zero => simp at hv;omega | succ v => omega
  have hv1 : v ≠ 1 := by intro he; apply hnc; apply Nat.lcm_eq_left_iff_dvd.1; simpa [he] using hv
  have hvd : v ≤ d := Nat.le_of_mul_le_mul_left (hv ▸ Nat.lcm_le_mul hc0 hd0) hc0
  have hvs : v < ℓ := by omega
  have hvc : v.Coprime ℓ := (hp.coprime_iff_not_dvd.2 fun h => hvs.not_ge (Nat.le_of_dvd hv0 h)).symm
  have hnew : c*v∈C := by
    apply Finset.mem_filter.2
    refine ⟨Nat.mem_divisors.2 ⟨hv ▸ Nat.lcm_dvd hdiv hdvd,hm0.ne'⟩,?_,
      hcop.mul_left hvc,A373687.practical_mul hpc hv0 (hvd.trans hle)⟩
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hmax : c*v ≤ c := Finset.le_max' C _ hnew
  nlinarith [Nat.mul_lt_mul_of_pos_left (by omega : 1<v) hc0]

end SomuTran.Density

#print axioms SomuTran.Density.bounded_practical_seed
