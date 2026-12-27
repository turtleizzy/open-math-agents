import Dec27CRSharpValue

/-! Split cubic residuals with a prescribed cofactor class.
Taking the class of one gives exact valuations at all marked primes. -/

namespace ThreeCubesResearch.CRSplit.Full

variable {b : ℤ} {d : ℕ}

theorem Plan.double (f : Plan b d) : Plan b (d*d) := by
  refine ⟨f.nz,Nat.mul_pos f.pos f.pos,?_,?_⟩
  · intro p pp pd
    exact f.good p pp ((pp.dvd_mul.mp pd).elim id id)
  by_contra bad
  obtain ⟨p,pp,pd,h⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,(pp.dvd_mul.mp pd).elim id id,h⟩) f.avoid

/-- Prescribe any cofactor class modulo the marked divisor. -/
theorem sharp_class (f : Plan b d) (u : ℤ) (M : ℕ) (L : ℤ) :
    ∃ Y W : ℤ, L<Y ∧ Y ≡ b+1 [ZMOD 3] ∧ Y%2=1-b%2 ∧
      (b%2=1 → 4∣Y) ∧ IsCoprime Y b ∧
      (∀ p : ℕ, p.Prime → 3<p → (p:ℤ)∣b → Y ≡ 1 [ZMOD p]) ∧
      GoodSeven b Y ∧ (9∣b → (Y^3-b)%27=1) ∧ Y^3-b=(d:ℤ)*W ∧ W ≡ u [ZMOD d] ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣Y^3-b → p%3=1 ∧ (p>M ∨ p∣d) := by
  have pr (p : ℕ) (pp : p.Prime) (pd : p∣d*d) : (p:ℤ)∣(d:ℤ)*u := by
    have e : p∣d := (pp.dvd_mul.mp pd).elim id id
    exact dvd_mul_of_dvd_left (by exact_mod_cast e) _
  obtain ⟨Y,hL,h3,h2,h4,hc,hl,h7,h9,he,hp⟩ := sharp_value f.double pr M L
  rw [Int.natCast_mul] at he
  obtain ⟨v,hv⟩ := he.symm.dvd
  refine ⟨Y,u+d*v,hL,h3,h2,h4,hc,hl,h7,h9,by linear_combination hv,?_,?_⟩
  · exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨v,by ring⟩)
  intro p pp hd
  have h := hp p pp hd
  exact ⟨h.1,h.2.imp_right (fun pd => (pp.dvd_mul.mp pd).elim id id)⟩

/-- All marked exponents are exact. The residual after removing d
is one modulo d in this construction. -/
theorem sharp (f : Plan b d) (M : ℕ) (L : ℤ) :
    ∃ Y : ℤ, L<Y ∧ Y ≡ b+1 [ZMOD 3] ∧ Y%2=1-b%2 ∧
      (b%2=1 → 4∣Y) ∧ IsCoprime Y b ∧
      (∀ p : ℕ, p.Prime → 3<p → (p:ℤ)∣b → Y ≡ 1 [ZMOD p]) ∧
      GoodSeven b Y ∧ (9∣b → (Y^3-b)%27=1) ∧ (d:ℤ)∣Y^3-b ∧
      IsCoprime (d:ℤ) ((Y^3-b)/d) ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣Y^3-b → p%3=1 ∧ (p>M ∨ p∣d) := by
  obtain ⟨Y,W,hL,h3,h2,h4,hc,hl,h7,h9,he,hw,hp⟩ := sharp_class f 1 M L
  refine ⟨Y,hL,h3,h2,h4,hc,hl,h7,h9,⟨W,he⟩,?_,hp⟩
  have dn : (d:ℤ)≠0 := by have := f.pos;omega
  rw [he,Int.mul_ediv_cancel_left _ dn]
  obtain ⟨v,hv⟩ := hw.dvd
  exact ⟨v,1,by linear_combination -hv⟩

#print axioms sharp_class
#print axioms sharp

end ThreeCubesResearch.CRSplit.Full
