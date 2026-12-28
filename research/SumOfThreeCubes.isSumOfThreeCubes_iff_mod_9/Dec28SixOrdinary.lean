import Dec28SixTarget

/-! Smooth points of the binary plane at the remaining primes. -/
namespace ThreeCubesResearch.Sixth

variable {n j : ℤ} {p : ℕ}

private theorem five : ∀ m b : ZMod 5, m ≠ 0 → b ≠ 0 → ∃ x y : ZMod 5,
        x^3+m*y^3=b ∧ (3*x^2≠0 ∨ 3*m*y^2≠0) := by
  have ht : ∀ b : ZMod 5, b≠0 → ∃ x : ZMod 5, x^3=b ∧ 3*x^2≠0 := by decide
  intro m b _ h
  obtain ⟨x,e,d⟩ := ht b h
  exact ⟨x,0,by simp [e],Or.inl d⟩

private theorem seven : ∀ b : ZMod 7, b ≠ 0 → ∃ x y : ZMod 7,
      x^3+ -2*y^3=b ∧ (3*x^2≠0 ∨ 3* -2*y^2≠0) := by decide

theorem smooth (hp : p.Prime) (hs : 5≤p) (hn : ¬(p:ℤ)∣n)
    (hw : ¬(p:ℤ)∣W n j) : ResidualPadic.Smooth (K n j) n p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ne := CRSplit.cast_ne hn
  have nk : (K n j:ZMod p)≠0 := by
    unfold K
    rw [Int.cast_mul]
    exact mul_ne_zero (by simpa using (CRSplit.prime_two_three hp (by omega)).1)
      (CRSplit.cast_ne (fun d => hw (dvd_mul_of_dvd_right d _)))
  by_cases h : 11≤p
  · exact ResidualPadic.regular h nk ne
  have al : ∀ q : Fin 11, q.val.Prime → 5≤q.val → q.val=5 ∨ q.val=7 := by decide
  rcases al ⟨p,by omega⟩ hp hs with ep|ep
  · change p=5 at ep
    subst p
    exact five _ _ nk ne
  change p=7 at ep
  subst p
  unfold ResidualPadic.Smooth
  rw [K_axis (p:=7) (dvd_mul_of_dvd_left (by decide) _)]
  exact seven _ ne

theorem at_ordinary (hp : p.Prime) (hs : 5≤p) (hn : ¬(p:ℤ)∣n)
    (hw : ¬(p:ℤ)∣W n j) (k : ℕ) : At n j p k := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,e⟩ := ResidualPadic.lift (smooth hp hs hn hw)
  let f : ℤ_[p] →+* ZMod (p^k) := PadicInt.toZModPow k
  apply use_form (m:= (f x).val) (c:= (f y).val) hp (fun d => hw (dvd_mul_of_dvd_left d _)) k
  · unfold form
    rw [← Nat.cast_pow,← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    simpa using congrArg f e
  exact fun d => (hn d).elim

#print axioms at_ordinary

end ThreeCubesResearch.Sixth
