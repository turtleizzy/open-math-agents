import Dec27CRWholeLocal

/-! Specializing the wholly split residual on an arithmetic progression. -/

namespace ThreeCubesResearch.CRSplit.Whole
variable {m b H K B C D t z : ℤ}

theorem Chart.local_open (c : Chart m b H K B C D t z)
    {p : ℕ} (hp : p.Prime) :
    ∃ a : ℤ, ∃ k : ℕ, ∀ r : ℤ, r ≡ a [ZMOD (p:ℤ)^k] → ¬ (p:ℤ)∣m^2*val D t z r ^3-b := by
  obtain ⟨a,ha⟩ := c.local_choice hp
  refine ⟨a,1,?_⟩
  rw [pow_one]
  intro r hr d
  have h := (((val_congr (D:=D) (t:=t) (z:=z) hr).pow 3).mul_left (m^2)).sub_right b
  exact ha (by simpa using dvd_add h.dvd d)

theorem Chart.grow (c : Chart m b H K B C D t z) (L x P : ℤ) (hx : 0≤x) (hp : 0<P) :
    ∃ i : ℤ, L<val D t z (x+P*i) := by
  let i := (L.natAbs+z.natAbs+6*t.natAbs+1:ℕ)
  let r := x+P*(i:ℤ)
  have e : (i:ℤ) ≤ r := by
    unfold r
    nlinarith [mul_nonneg (show 0≤P-1 by omega) (Int.natCast_nonneg i)]
  have gr : 0<r ∧ L-z<r ∧ -6*t<r := by unfold i at e;omega
  have gd := c.positive
  have g : 1≤6*t+3*D*r := by
    nlinarith [mul_nonneg (show 0≤3*D-1 by omega) gr.1.le]
  refine ⟨i,?_⟩
  change L<z+6*t*r+3*D*r^2
  nlinarith [mul_nonneg (show 0≤6*t+3*D*r-1 by omega) gr.1.le]

/-- At designated split primes we keep an arbitrary open condition on the
parameter. Other small primes and all inert primes are excluded. -/
theorem Chart.progression (c : Chart m b H K B C D t z) (M : ℕ)
    (T : ℕ → Prop) (Q : ℕ → ℤ → Prop)
    (hs : ∀ p : ℕ, p.Prime → p≤M → T p → p%3=1)
    (h : ∀ p : ℕ, p.Prime → p≤M → T p → ∃ a : ℤ, ∃ k : ℕ,
      ∀ r : ℤ, r ≡ a [ZMOD (p:ℤ)^k] → Q p r) :
    ∃ x P : ℤ, 0≤x ∧ 0<P ∧ ∀ i : ℤ,
      (∀ p : ℕ, p.Prime → p≤M → T p → Q p (x+P*i)) ∧
      (∀ p : ℕ, p.Prime → (p:ℤ)∣m^2*val D t z (x+P*i)^3-b →
        p%3=1 ∧ (p>M ∨ T p)) := by
  classical
  let R := m^2*C^3-b*D^3
  let N := max M R.natAbs
  let A (p : ℕ) (r : ℤ) := if p≤M ∧ T p then Q p r else ¬(p:ℤ)∣m^2*val D t z r ^3-b
  have ha (p : ℕ) (hp : p.Prime) (_ : p≤N) :
      ∃ a : ℤ, ∃ k : ℕ, ∀ r : ℤ, r ≡ a [ZMOD (p:ℤ)^k] → A p r := by
    by_cases e : p≤M ∧ T p
    · simpa only [A,if_pos e] using h p hp e.1 e.2
    simpa only [A,if_neg e] using c.local_open hp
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
    exact (show ¬(p:ℤ)∣m^2*val D t z (x+P*i)^3-b by
      simpa only [A,if_neg e] using hall i p pp g) d
  refine ⟨?_,Or.inl (lt_of_le_of_lt (le_max_left _ _) hl)⟩
  by_contra bad
  have hr : (p:ℤ)∣R := (c.move (x+P*i)).restrict pp bad d
  have hd : p∣R.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hr
  have ne : R≠0 := c.nonzero
  exact (not_lt_of_ge ((Nat.le_of_dvd (by omega) hd).trans (le_max_right M _))) hl

theorem Chart.specialize (c : Chart m b H K B C D t z) (M : ℕ)
    (T : ℕ → Prop) (Q : ℕ → ℤ → Prop)
    (hs : ∀ p : ℕ, p.Prime → p≤M → T p → p%3=1)
    (h : ∀ p : ℕ, p.Prime → p≤M → T p → ∃ a : ℤ, ∃ k : ℕ,
      ∀ r : ℤ, r ≡ a [ZMOD (p:ℤ)^k] → Q p r) (L : ℤ) :
    ∃ r : ℤ, L<val D t z r ∧
      (∀ p : ℕ, p.Prime → p≤M → T p → Q p r) ∧
      (∀ p : ℕ, p.Prime → (p:ℤ)∣m^2*val D t z r^3-b → p%3=1 ∧ (p>M ∨ T p)) := by
  obtain ⟨x,P,hx,hp,he⟩ := c.progression M T Q hs h
  obtain ⟨i,hi⟩ := c.grow L x P hx hp
  exact ⟨x+P*i,hi,he i⟩

theorem Base.split_unbounded (f : Base m b) (M : ℕ) (L : ℤ) :
    ∃ z : ℤ, L<z ∧ z%3=1 ∧ (m^2*z^3-b)%2=1 ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣m^2*z^3-b → p>M ∧ p%3=1 := by
  obtain ⟨H,K,B,s⟩ := f.find_seed
  obtain ⟨C,D,t,z,c⟩ := s.make_chart
  obtain ⟨r,hr,_,h⟩ := c.specialize M (fun _ => False) (fun _ _ => True)
    (by simp) (by simp) L
  have cr := c.move r
  exact ⟨_,hr,cr.mod_z,cr.parity,fun p pp d => ⟨(h p pp d).2.resolve_right id,(h p pp d).1⟩⟩

#print axioms Chart.progression
#print axioms Base.split_unbounded

end ThreeCubesResearch.CRSplit.Whole
