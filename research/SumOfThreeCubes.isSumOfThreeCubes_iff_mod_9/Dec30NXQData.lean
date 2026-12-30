import Dec30NXQProd

/-! Applying rational cubic reciprocity to a norm at which the coefficient is cubical. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual CubicJacobi CubicLocal CubicFrobenius QuadraticAlgebra

set_option maxHeartbeats 2000000

namespace Tangent

structure Good (n : ℤ) (C : Eis) : Prop where
  cube : ∃ d : ℤ, C.norm∣n-d^3
  cop : IsCoprime n C.norm
  tri : ¬3∣C.norm
  real : ∀ p : ℕ, p.Prime → (p:ℤ)∣n → (p:ℤ)∣C.im

variable {n : ℤ} {C D : Eis} {l : List ℕ}

theorem Good.conjugate (g : Good n C) : Good n (star C) := by
  exact ⟨by simpa using g.cube,by simpa using g.cop,by simpa using g.tri,
    fun p hp hd => by simpa using g.real p hp hd⟩

theorem Good.balance (g : Good n C) (i : ∀ q∈l, Nat.Prime q)
    (h : (l.prod:ℤ)=n ∨ (l.prod:ℤ)= -n) (v : D.norm=C.norm)
    (a : 3∣D.im) : Balanced l D := by
  have cop : IsCoprime n D.norm := by rw [v];exact g.cop
  refine primary_reciprocity (TripleReciprocity.regular i h cop) ?_
    (by rw [v];exact g.tri) a
  intro p hp _ hd
  obtain ⟨d,k⟩ := g.cube
  rw [v] at hd
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hd.trans k)
  push_cast at e
  rcases h with h|h
  · exact ⟨d,by rw [←Int.cast_natCast,h];linear_combination -e⟩
  exact ⟨-d,by rw [←Int.cast_natCast,h,Int.cast_neg];linear_combination e⟩

theorem Good.list (g : Good n C) (i : ∀ q∈l, Nat.Prime q)
    (h : (l.prod:ℤ)=n ∨ (l.prod:ℤ)= -n) :
    Regular l C ∧ ∀ q ∈ l, (q:ℤ)∣C.im := by
  refine ⟨TripleReciprocity.regular i h g.cop,?_⟩
  intro q hq
  have d : (q:ℤ)∣(l.prod:ℤ) := Int.ofNat_dvd.mpr (List.dvd_prod hq)
  apply g.real _ (i _ hq)
  rcases h with h|h <;> rw [h] at d <;> simpa using d

#print axioms Good.balance
end Tangent

end ThreeCubesResearch.NX
