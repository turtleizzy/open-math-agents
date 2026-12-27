import Dec27CRProfile

/-! Extracting the terms of least valuation from a finite sum by
ordinary cancellation of a common power and a map to the residue field. -/

namespace ThreeCubesResearch.CubicReturn

variable {K R I : Type*} [CommRing R] [IsDomain R] [Field K]
  {π : R} {ρ : R →+* K} {r : R}
  {s : Finset I} {d : I → ℕ} {u : I → R} {e : ℕ}

theorem least_power (np : π ≠ 0) (rp : ρ π=0)
    (h : (∑ i ∈ s, π^(d i) * u i) = π^e*r)
    (a : ∀ i ∈ s, e ≤ d i) :
    (∑ i ∈ s, if d i=e then ρ (u i) else 0) = ρ r := by
  have c : (∑ i ∈ s, π^(d i-e)*u i) = r := by
    apply mul_left_cancel₀ (pow_ne_zero e np)
    rw [←h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i si
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (a i si)]
  rw [←c,map_sum]
  apply Finset.sum_congr rfl
  intro i si
  by_cases h₀ : d i=e
  · simp [h₀]
  have k : d i-e ≠ 0 := by have := a i si;omega
  rw [map_mul,map_pow,rp,zero_pow k,zero_mul,if_neg h₀]

theorem leading_bound (np : π ≠ 0) (rp : ρ π=0)
    (h : (∑ i ∈ s, π^(d i)*u i) = π^e*r)
    (nz : ρ r≠0) : ∃ i ∈ s, d i ≤ e := by
  by_contra! he
  have a := least_power np rp h (fun i si => (he i si).le)
  exact nz (a.symm.trans (Finset.sum_eq_zero fun i si => if_neg (he i si).ne'))

theorem weighted (np : π ≠ 0) (rp : ρ π=0)
    {p q L : ℤ} (hq : 0 < q) (hL : L ≤ 0) (l : ℕ)
    (h : (∑ i ∈ s, π^(d i)*u i) = if l=9 then π^e*r else 0)
    (le : ∀ i ∈ s, L ≤ q*((d i:ℤ)-e)+p*((l:ℤ)-9)) :
    (∑ i ∈ s, if q*((d i:ℤ)-e)+p*((l:ℤ)-9)=L then ρ (u i) else 0) =
      if L=0 ∧ l=9 then ρ r else 0 := by
  by_cases hey : L=0 ∧ l=9
  · rcases hey with ⟨rfl,rfl⟩
    norm_num at h le ⊢
    have b (i : I) (si : i ∈ s) : e ≤ d i := by
      have t := nonneg_of_mul_nonneg_right (le i si) hq
      omega
    rw [←least_power np rp h b]
    apply Finset.sum_congr rfl
    intro i _
    simp [hq.ne',sub_eq_zero]
  rw [if_neg hey]
  by_cases hit : ∃ j ∈ s, q*((d j:ℤ)-e)+p*((l:ℤ)-9)=L
  · obtain ⟨j,sj,hj⟩ := hit
    have b (i : I) (si : i ∈ s) : d j ≤ d i := by
      have t : q * ((d j:ℤ)-e) ≤ q*((d i:ℤ)-e) := by linarith only [hj,le i si]
      have u := le_of_mul_le_mul_left t hq
      omega
    have a : ∃ w : R, ρ w=0 ∧ (∑ i ∈ s, π^(d i)*u i) = π^(d j)*w := by
      by_cases l9 : l=9
      · subst l
        have k : L < 0 := by omega
        have de : d j < e := by
          norm_num at hj
          have t := neg_of_mul_neg_right (hj.trans_lt k) hq.le
          omega
        refine ⟨π^(e-d j)*r,?_,?_⟩
        · rw [map_mul,map_pow,rp,zero_pow (by omega : e-d j≠0),zero_mul]
        rw [h,if_pos rfl,←mul_assoc,←pow_add,Nat.add_sub_of_le de.le]
      exact ⟨0,map_zero _,by rw [h,if_neg l9,mul_zero]⟩
    obtain ⟨w,hw,he⟩ := a
    refine Eq.trans ?_ ((least_power np rp he b).trans hw)
    apply Finset.sum_congr rfl
    intro i _
    simp only [←hj,add_left_inj,mul_right_inj' hq.ne',sub_left_inj,Int.natCast_inj]
  exact Finset.sum_eq_zero fun i si => if_neg fun e₀ => hit ⟨i,si,e₀⟩

#print axioms weighted
end ThreeCubesResearch.CubicReturn
