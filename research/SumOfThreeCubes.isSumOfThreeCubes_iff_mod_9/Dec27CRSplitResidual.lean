import Dec27CRSplitCRT

/-! Split residuals at level 3m with 3 not dividing m. -/

namespace ThreeCubesResearch.CRSplit
variable {m H K B C D t z : ℤ}

/-- At designated split primes we keep an arbitrary open condition on the
parameter. Other small primes and all inert primes are excluded. -/
theorem Chart.progression (c : Chart m H K B C D t z) (h3 : ¬3∣m) (M : ℕ)
    (T : ℕ → Prop) (Q : ℕ → ℤ → Prop)
    (hs : ∀ p : ℕ, p.Prime → p≤M → T p → p%3=1)
    (h : ∀ p : ℕ, p.Prime → p≤M → T p → ∃ a : ℤ, ∃ k : ℕ,
      ∀ r : ℤ, r ≡ a [ZMOD (p:ℤ)^k] → Q p r) :
    ∃ x P : ℤ, 0≤x ∧ 0<P ∧ ∀ i : ℤ,
      (∀ p : ℕ, p.Prime → p≤M → T p → Q p (x+P*i)) ∧
      (∀ p : ℕ, p.Prime → (p:ℤ)∣m^2*val D t z (x+P*i)^3-3 →
        p%3=1 ∧ (p>M ∨ T p)) := by
  classical
  let R := m^2*C^3-3*D^3
  let N := max M R.natAbs
  let A (p : ℕ) (r : ℤ) := if p≤M ∧ T p then Q p r else ¬(p:ℤ)∣m^2*val D t z r ^3-3
  have ha (p : ℕ) (hp : p.Prime) (_ : p≤N) :
      ∃ a : ℤ, ∃ k : ℕ, ∀ r : ℤ, r ≡ a [ZMOD (p:ℤ)^k] → A p r := by
    by_cases e : p≤M ∧ T p
    · simpa only [A,if_pos e] using h p hp e.1 e.2
    simpa only [A,if_neg e] using c.local_open h3 hp
  obtain ⟨x,P,hx,hp,hall⟩ := patch N A ha
  refine ⟨x,P,hx,hp,?_⟩
  intro i
  constructor
  · intro p pp pl ht
    simpa only [A,if_pos (And.intro pl ht)] using hall i p pp (pl.trans (le_max_left _ _))
  intro p pp d
  by_cases e : p≤M ∧ T p
  · exact ⟨hs p pp e.1 e.2,Or.inr e.2⟩
  have hl : N<p := by
    by_contra! g
    exact (show ¬(p:ℤ)∣m^2*val D t z (x+P*i)^3-3 by
      simpa only [A,if_neg e] using hall i p pp g) d
  refine ⟨?_,Or.inl (lt_of_le_of_lt (le_max_left _ _) hl)⟩
  by_contra bad
  have hr : (p:ℤ)∣R := (c.move (x+P*i)).restrict h3 pp bad d
  have hd : p∣R.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hr
  have ne : R≠0 := c.nonzero h3
  exact (not_lt_of_ge ((Nat.le_of_dvd (by omega) hd).trans (le_max_right M _))) hl

theorem Chart.specialize (c : Chart m H K B C D t z) (h3 : ¬3∣m) (M : ℕ)
    (T : ℕ → Prop) (Q : ℕ → ℤ → Prop)
    (hs : ∀ p : ℕ, p.Prime → p≤M → T p → p%3=1)
    (h : ∀ p : ℕ, p.Prime → p≤M → T p → ∃ a : ℤ, ∃ k : ℕ,
      ∀ r : ℤ, r ≡ a [ZMOD (p:ℤ)^k] → Q p r) (L : ℤ) :
    ∃ r : ℤ, L<val D t z r ∧
      (∀ p : ℕ, p.Prime → p≤M → T p → Q p r) ∧
      (∀ p : ℕ, p.Prime → (p:ℤ)∣m^2*val D t z r^3-3 → p%3=1 ∧ (p>M ∨ T p)) := by
  obtain ⟨x,P,hx,hp,he⟩ := c.progression h3 M T Q hs h
  obtain ⟨i,hi⟩ := c.grow L x P hx hp
  exact ⟨x+P*i,hi,he i⟩

theorem split_unbounded (hm : 0<m) (h3 : ¬3∣m) (M : ℕ) (L : ℤ) :
    ∃ z : ℤ, L<z ∧ z%3=1 ∧ 2∣m*z ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣m^2*z^3-3 → p>M ∧ p%3=1 := by
  obtain ⟨H,K,B,s⟩ := find_seed hm h3
  obtain ⟨C,D,t,z,c⟩ := s.make_chart
  obtain ⟨r,hr,_,h⟩ := c.specialize h3 M (fun _ => False) (fun _ _ => True)
    (by simp) (by simp) L
  have cr := c.move r
  exact ⟨_,hr,cr.mod_z h3,cr.pair,fun p pp d => ⟨(h p pp d).2.resolve_right id,(h p pp d).1⟩⟩

theorem big_residual (hm : 0<m) (hz : 1<z) : 1<m^2*z^3-3 := by
  have a : 1≤m^2 := by nlinarith
  have b : 8≤z^3 := by
    have h : (2:ℤ)≤z := by omega
    exact pow_le_pow_left₀ (by decide) h 3
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

theorem split_residual (m : ℤ) (hm : 0<m) (h3 : ¬3∣m) (M : ℕ) :
    ∃ z : ℤ, z%3=1 ∧ 1<m^2*z^3-3 ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣m^2*z^3-3 → p>M ∧ p%3=1 := by
  obtain ⟨z,hz,e,_,h⟩ := split_unbounded hm h3 M 1
  exact ⟨z,e,big_residual hm hz,h⟩

/-- A single cube at any level 3m has residual m times an integer supported
on arbitrarily large split primes. This is not a two-cube representation. -/
theorem split_coordinate (m : ℤ) (hm : 0<m) (h3 : ¬3∣m) (M : ℕ) (L : ℤ) :
    ∃ W A : ℤ, L<W ∧ W^3-3*m=m*A ∧ 1<A ∧ 2∣W ∧ W ≡ m [ZMOD 3] ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣A → p>M ∧ p%3=1 := by
  obtain ⟨z,hz,e,h2,h⟩ := split_unbounded hm h3 M (max L 1)
  refine ⟨m*z,_,?_,?_,big_residual hm (by omega : 1<z),h2,?_,h⟩
  · have hl : L<z := by omega
    nlinarith [mul_nonneg (show 0≤m-1 by omega) (show 0≤z by omega)]
  · ring
  · have he : z ≡ 1 [ZMOD 3] := e
    simpa using he.mul_left m

#print axioms Chart.progression
#print axioms split_unbounded
#print axioms split_residual
#print axioms split_coordinate

end ThreeCubesResearch.CRSplit
