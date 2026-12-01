import OMAStatements.S_oeis_a167485

namespace A167485

private theorem prefix_at_cutoff (T : ℕ) (xs : List ℕ) (hs : xs.Pairwise (· ≤ ·)) :
    ∃ j, xs.take j = xs.filter (fun x => decide (x ≤ T)) := by
  induction xs with
  | nil => exact ⟨0, rfl⟩
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hs
    by_cases h : x ≤ T
    · obtain ⟨j, hj⟩ := ih hxs
      exact ⟨j + 1, by simp [h, hj]⟩
    · have hn : xs.filter (fun y => decide (y ≤ T)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        simpa using (show ¬ y ≤ T from fun hyT => h ((hx y hy).trans hyT))
      exact ⟨0, by simp [h, hn]⟩

/-- Distinct primes in a short interval are precisely the nonunit divisors of
their product up to its upper endpoint. Thus every one of their subset sums,
augmented by one, is an initial divisor sum. -/
theorem initial_of_prime_sum {b T : ℕ} (S : Finset ℕ) (hT : T < b ^ 2)
    (hS : ∀ p ∈ S, p.Prime ∧ b ≤ p ∧ p ≤ T) :
    ∃ m : ℕ, 0 < m ∧ OMA.S_oeis_a167485.IsInitialDivisorSum m (1 + ∑ p ∈ S, p) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact ⟨1, by decide, 1, by simp⟩
  have h1T := (hS q hq).1.one_lt.le.trans (hS q hq).2.2
  let m := ∏ p ∈ S, p
  have hm : 0 < m := Finset.prod_pos (fun p hp => (hS p hp).1.pos)
  have hfactor {p : ℕ} (hp : p.Prime) (hd : p ∣ m) : p ∈ S := by
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
    have he : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS q hq).1).mp hpq
    simpa [he] using hq
  have hdivs : m.divisors.filter (· ≤ T) = insert 1 S := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hxT⟩
      by_cases h1 : x = 1
      · exact Or.inl h1
      right
      have hxm := (Nat.mem_divisors.mp hx).1
      by_cases hp : x.Prime
      · exact hfactor hp hxm
      have hf := hfactor (Nat.minFac_prime h1) ((Nat.minFac_dvd x).trans hxm)
      have hmin := (hS _ hf).2.1
      have hsq := Nat.minFac_sq_le_self (Nat.pos_of_mem_divisors hx) hp
      exact False.elim ((not_lt_of_ge ((Nat.pow_le_pow_left hmin 2).trans hsq))
        (hxT.trans_lt hT))
    · rintro (rfl | hx)
      · exact ⟨Nat.one_mem_divisors.mpr hm.ne', h1T⟩
      · exact ⟨Nat.mem_divisors.mpr ⟨Finset.dvd_prod_of_mem id hx, hm.ne'⟩, (hS x hx).2.2⟩
  have h1 : 1 ∉ S := fun h => Nat.not_prime_one (hS 1 h).1
  let xs := m.divisors.sort (· ≤ ·)
  obtain ⟨j, hj⟩ := prefix_at_cutoff T xs (Finset.pairwise_sort ..)
  refine ⟨m, hm, j, ?_⟩
  change (xs.take j).sum = _
  rw [hj]
  have hn : xs.Nodup := Finset.sort_nodup ..
  have hf := List.sum_toFinset id (hn.filter (fun x => decide (x ≤ T)))
  simp only [List.map_id] at hf
  rw [← hf, List.toFinset_filter]
  simp [xs, Finset.sort_toFinset, hdivs, Finset.sum_insert, h1]

private theorem excluded_prefix_sums {m : ℕ} (hm : 0 < m) (xs : List ℕ)
    (hs : xs.Pairwise (· < ·))
    (hd : ∀ x ∈ xs, x ∈ m.divisors)
    (hi : ∀ x ∈ xs, ∀ y ∈ m.divisors, y ≤ x → y ∈ xs) :
    xs.sum ≠ 2 ∧ xs.sum ≠ 5 := by
  cases xs with
  | nil => decide
  | cons x xs =>
    have hpos := Nat.pos_of_mem_divisors (hd x (by simp))
    have h1 := hi x (by simp) 1 (Nat.one_mem_divisors.mpr hm.ne') hpos
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hs
    have he : x = 1 := by
      rcases List.mem_cons.mp h1 with h | h
      · exact h.symm
      · have := hx 1 h
        omega
    subst x
    cases xs with
    | nil => decide
    | cons y ys =>
      have hy : 1 < y := hx y (by simp)
      cases ys with
      | nil =>
        have h4 : y ≠ 4 := by
          rintro rfl
          have h4d := (Nat.mem_divisors.mp (hd 4 (by simp))).1
          have h2d := Nat.mem_divisors.mpr ⟨(by decide : 2 ∣ 4).trans h4d, hm.ne'⟩
          have := hi 4 (by simp) 2 h2d (by decide)
          simp at this
        simp only [List.sum_cons, List.sum_nil, add_zero]
        omega
      | cons z zs =>
        have hz : y < z := (List.pairwise_cons.mp hxs).1 z (by simp)
        simp only [List.sum_cons]
        omega

/-- The missing values 2 and 5 cannot occur for any positive integer. -/
theorem exclusions {m n : ℕ} (hm : 0 < m)
    (h : OMA.S_oeis_a167485.IsInitialDivisorSum m n) : n ≠ 2 ∧ n ≠ 5 := by
  obtain ⟨j, rfl⟩ := h
  let xs := m.divisors.sort (· ≤ ·)
  have hs : (xs.take j ++ xs.drop j).Pairwise (· < ·) := by
    rw [List.take_append_drop]
    exact m.divisors.sortedLT_sort.pairwise
  obtain ⟨hl, _, hab⟩ := List.pairwise_append.mp hs
  apply excluded_prefix_sums hm (xs.take j) hl
  · intro x hx
    apply (Finset.mem_sort (· ≤ ·)).mp
    change x ∈ xs
    rw [← List.take_append_drop j xs]
    exact List.mem_append_left _ hx
  · intro x hx y hy hyx
    have hym : y ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr hy
    rw [← List.take_append_drop j xs] at hym
    exact (List.mem_append.mp hym).resolve_right (fun hh => (hyx.not_gt (hab x hx y hh)))

end A167485
