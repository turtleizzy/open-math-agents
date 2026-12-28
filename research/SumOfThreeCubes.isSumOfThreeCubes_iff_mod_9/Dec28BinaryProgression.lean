import Dec28BinaryCover

/-! A simultaneous local condition equivalent to admissibility, with both types of modulus. -/
namespace ThreeCubesResearch.BinaryRoot

open CRSplit SumOfThreeCubes

variable {n m q b t r l : ℤ} {M : ℕ}

/-- At every point in the t progression there is a full progression of shifts. -/
def Progression (n : ℤ) (M : ℕ) (m q b t : ℤ) : Prop :=
  ∀ u : ℤ, t ≡ u [ZMOD 9*m*(b^4*q^6)] →
    ∃ r l : ℤ, r≠0 ∧ Chart n m q b r u ∧ r ≡ -1 [ZMOD b*q] ∧
      (∀ j : ℤ, Test n M q b r u (l+9*m*b*q*r*j)) ∧
      (Inert n q → ∀ v w : ℤ, rem q r v ≠ w^3)

theorem Ready.progression (h : Ready n m q b t) (cv : Cover M m) :
    Progression n M m q b t := by
  intro u hu
  obtain ⟨r,a,hr⟩ := (h.move hu).chart cv.1
  obtain ⟨l,f⟩ := a.fit
  refine ⟨r,l,a.ne_r h.primes.ib,a,hr,?_,fun i =>
    no_rem_inert i.prime i.residue (marked_not_dvd a i)⟩
  exact fun j => ⟨eq_of_chart a.eq _,fun p hp d =>
    a.local_fit (f.move j) (cv.include_prime hp.out d)⟩

def Supply (n : ℤ) : Prop :=
  ∀ M : ℕ, 0<M → ∃ m : ℤ, Cover M m ∧
    ∀ P : ℕ, ∃ b : ℤ, P<b.natAbs ∧ Inert n b ∧ ∀ Q : ℕ,
      (∃ q t : ℤ, Q<q ∧ Split q ∧ Progression n M m q b t) ∧
      (∃ q t : ℤ, Q<q.natAbs ∧ Inert n q ∧ Progression n M m q b t)

theorem supply_iff (hn : n≠0) :
    Supply n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  constructor
  · intro h
    apply (LocalSolutions.padic_iff n).mp
    intro p hp
    obtain ⟨m,_,g⟩ := h p hp.out.pos
    obtain ⟨b,_,_,c⟩ := g 0
    obtain ⟨q,t,_,_,a⟩ := (c 0).2
    obtain ⟨r,l,_,_,_,f,_⟩ := a t (Int.ModEq.refl _)
    exact (f 0).padic (dvd_refl p)
  intro ha M hM
  obtain ⟨m,cv⟩ := cover hM
  refine ⟨m,cv,fun P => ?_⟩
  obtain ⟨b,hb,ib,a⟩ := prepare_both hn ha cv.1 P
  refine ⟨b,hb,ib,fun Q => ?_⟩
  obtain ⟨⟨q,t,hq,s,c⟩,⟨v,u,hv,i,c'⟩⟩ := a Q
  exact ⟨⟨q,t,hq,s,c.progression cv⟩,⟨v,u,hv,i,c'.progression cv⟩⟩

#print axioms Ready.progression
#print axioms supply_iff

end ThreeCubesResearch.BinaryRoot
