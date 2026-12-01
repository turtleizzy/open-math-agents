import Mathlib

namespace A399669

/-- At multiples of three, any finite set of trial primes can be avoided
simultaneously by the four forms r, r−2, 2n+2−r and 2n−r in residue space. -/
theorem twin_local_compatibility {n : ℕ} (hn : 3 ∣ n)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    ∃ r : ℕ, ∀ p ∈ P, r%p ≠ 0 ∧ r%p ≠ 2%p ∧
      r%p ≠ (2*n+2)%p ∧ r%p ≠ (2*n)%p := by
  classical
  let bad (p : ℕ) : Finset ℕ := {0,2%p,(2*n+2)%p,(2*n)%p}
  have local' (p : ℕ) (hpp : p.Prime) : ∃ t < p, t ∉ bad p := by
    by_cases h2 : p=2
    · subst p; refine ⟨1,by decide,?_⟩; simp [bad]
    by_cases h3 : p=3
    · subst p; refine ⟨1,by decide,?_⟩
      have h1 : (2*n+2)%3=2 := by omega
      have h0 : (2*n)%3=0 := by omega
      simp [bad,h1,h0]
    have h5 : 5≤p := by
      have := hpp.two_le
      have h4 : p≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hpp
      omega
    have hc : (bad p).card≤4 := by
      unfold bad
      calc
        _ ≤ _ := Finset.card_insert_le _ _
        _ ≤ _ := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ = _ := by simp
    obtain ⟨t,ht,hbad⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (bad p).card < (Finset.range p).card by simpa using hc.trans_lt (by omega : 4<p))
    exact ⟨t,Finset.mem_range.mp ht,hbad⟩
  let t (p : ℕ) := if H : p.Prime then (local' p H).choose else 0
  have hc : Set.Pairwise (P : Set ℕ) (fun a b => Nat.Coprime a b) := by
    intro p hpm q hqm hne
    apply (hp p hpm).coprime_iff_not_dvd.mpr
    intro hdiv
    rcases (hp q hqm).eq_one_or_self_of_dvd p hdiv with he | he
    · exact (hp p hpm).ne_one he
    · exact hne he
  let r := Nat.chineseRemainderOfFinset t id P (fun p h => (hp p h).ne_zero) hc
  refine ⟨r.val, ?_⟩
  intro p h
  have hpp := hp p h
  have ht : t p < p ∧ t p ∉ bad p := by simpa [t,hpp] using (local' p hpp).choose_spec
  have hr : r.val % p = t p % p := r.property p h
  rw [hr,Nat.mod_eq_of_lt ht.1]
  simpa [bad] using ht.2

#print axioms twin_local_compatibility

end A399669
