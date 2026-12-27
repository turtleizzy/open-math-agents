import Dec27CRWholeScale

/-! Every integer has a completely split difference with a cube. The
sign is chosen so that admissible levels also have a two-cube residue
at nine. This result controls divisors, not the exact two-cube trace. -/

namespace ThreeCubesResearch.CRSplit.Whole

private theorem zero_output (M : ℕ) (L : ℤ) :
    ∃ x : ℤ, L<x ∧ x%2=1-(0:ℤ)%2 ∧
      (Oriented 0 → (x^3-0)%9=1 ∨ (x^3-0)%9=7) ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣x^3-0 → p>M ∧ p%3=1 := by
  obtain ⟨q,hq,pq,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq (max M L.natAbs)
    (by decide : (18:ℕ)≠0) (by exact ⟨1,0,by ring⟩ : IsCoprime (1:ℤ) (18:ℕ))
  have h := he.pow 3
  unfold Int.ModEq at h he
  refine ⟨q,by omega,by omega,fun _ => Or.inl (by norm_num at h ⊢;omega),?_⟩
  intro p hp d
  rw [sub_zero] at d
  have e := (Nat.prime_dvd_prime_iff_eq hp pq).mp
    (hp.dvd_of_dvd_pow (by exact_mod_cast d : p∣q^3))
  omega

theorem cop_level {b x : ℤ} (ne : b≠0)
    (h : ∀ p : ℕ, p.Prime → (p:ℤ)∣x^3-b → b.natAbs<p) :
    IsCoprime x b := by
  apply coprime_of_prime
  intro p hp dx db
  have hl := h p hp (dvd_sub (dvd_pow dx (by decide : 3≠0)) db)
  have hd : p∣b.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr db
  exact (not_lt_of_ge (Nat.le_of_dvd (by omega) hd)) hl

private theorem standard_output {b : ℤ} (ho : b%3=0 ∨ b%3=2) (M : ℕ) (L : ℤ) :
    ∃ x : ℤ, L<x ∧ x%2=1-b%2 ∧
      (Oriented b → (x^3-b)%9=1 ∨ (x^3-b)%9=7) ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣x^3-b → p>M ∧ p%3=1 := by
  by_cases ne : b=0
  · subst b
    exact zero_output M L
  obtain ⟨m,h,s⟩ := scaling ho
  exact s.output ne M L

/-- All prime divisors of the difference from a cube are split and can
avoid any finite set. We ensure a compatible parity and, at admissible
levels, a compatible residue at nine. For nonzero n the chosen cube base
is coprime to n. The sign s orients both large quantities positively. -/
theorem wholly_split (n : ℤ) (M : ℕ) (L : ℤ) :
    ∃ s W : ℤ, (s=1 ∨ s= -1) ∧ L<s*W ∧ L<s*(W^3-n) ∧
      W%2=1-n%2 ∧ (n≠0 → IsCoprime W n) ∧
      (n%9≠4 → n%9≠5 → (s*(W^3-n))%9=1 ∨ (s*(W^3-n))%9=7) ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣W^3-n → p>M ∧ p%3=1 := by
  obtain ⟨s,hs,ho,h₉⟩ := orient n
  obtain ⟨x,hx,h₂,h₉',hp⟩ := standard_output ho (max M n.natAbs) (|L|+|n|+1)
  have e : s*((s*x)^3-n)=x^3-s*n := by rcases hs with rfl|rfl <;> ring
  have h (p : ℕ) (pp : p.Prime) (d : (p:ℤ)∣(s*x)^3-n) : max M n.natAbs<p ∧ p%3=1 := by
    apply hp p pp
    rw [←e]
    exact dvd_mul_of_dvd_right d _
  have hl : L+|n|<x := by linarith [le_abs_self L]
  have px : 1<x := by linarith [abs_nonneg L,abs_nonneg n]
  refine ⟨s,s*x,hs,?_,?_,?_,fun ne => cop_level ne
    (fun p pp d => lt_of_le_of_lt (le_max_right _ _) (h p pp d).1),?_,?_⟩
  · rw [←mul_assoc,show s*s=1 by rcases hs with rfl|rfl <;> decide,one_mul]
    linarith [abs_nonneg n]
  · rw [e]
    have h₁ : s*n≤|n| := by rcases hs with rfl|rfl <;> simp [le_abs_self,neg_le_abs]
    have hg : x≤x^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr px.le) (show 0≤x*(x+1) by positivity)]
    linarith
  · rcases hs with rfl|rfl <;> norm_num at h₂ ⊢ <;> omega
  · intro h₄ h₅
    rw [e]
    exact h₉' (h₉ h₄ h₅)
  · exact fun p pp d => ⟨lt_of_le_of_lt (le_max_left _ _) (h p pp d).1,(h p pp d).2⟩

theorem split_difference (n : ℤ) (M : ℕ) :
    ∃ W : ℤ, ∀ p : ℕ, p.Prime → (p:ℤ)∣W^3-n → p>M ∧ p%3=1 := by
  obtain ⟨_,W,_,_,_,_,_,_,h⟩ := wholly_split n M 0
  exact ⟨W,h⟩

#print axioms wholly_split
#print axioms split_difference

end ThreeCubesResearch.CRSplit.Whole
