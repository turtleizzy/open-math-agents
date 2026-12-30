import Dec30NXSolidField

/-! An integral cubic norm approximant with split support at all extra primes. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

variable {p : ℕ} [hp : Fact p.Prime] {n : ℤ} {X A C : Eis}

theorem vanishing_component (h : p%3=1) (e : (p:ℤ)∣X.norm) :
    ∃ f : Eis →+* ZMod p, f X=0 := by
  obtain ⟨f⟩ := PrimeImage.split_reduction h
  have u := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr e
  have t : (X.norm:Eis) = X*star X := by
    simpa using algebraMap_norm_eq_mul_star X
  rw [←map_intCast f,t,map_mul] at u
  rcases mul_eq_zero.mp u with j|j
  · exact ⟨f,j⟩
  exact ⟨f.comp (starRingEnd Eis),j⟩

theorem supported_eval (B : Eis) (e : (p:ℤ)∣(norm3 (n:Eis) A B C).norm)
    (i : ¬(p:ℤ)∣A.norm ∨ ¬(p:ℤ)∣B.norm) : At p n := by
  by_contra t
  obtain ⟨f,u⟩ := vanishing_component (split t) e
  rw [map_norm,map_intCast] at u
  exact t (root_of_norm u (i.imp (InertSymbol.nonzero f) (InertSymbol.nonzero f)))

variable {m : ℤ}

theorem first (h : m≠0) (n : ℤ) (A B C : Eis) :
    ∃ T : Eis, EqE m (norm3 (n:Eis) A B C) T ∧
      ∀ p : ℕ, p.Prime → ¬(p:ℤ)∣m → (p:ℤ)∣T.norm → At p n := by
  obtain ⟨a,j,i⟩ := avoid_zero h A.re
  let R : Eis := ⟨a,A.im⟩
  have q : EqE m A R := ⟨j,Int.ModEq.refl _⟩
  have r : R.norm≠0 := (EisensteinResidual.norm_pos
    (fun w => i (congrArg QuadraticAlgebra.re w))).ne'
  obtain ⟨b,v,_,s⟩ := steer r h B.re
  obtain ⟨c,t,_,l⟩ := steer r h (B.im+1)
  let S : Eis := ⟨b,c-1⟩
  have k : EqE m B S := ⟨v,by simpa [S] using t.sub_right 1⟩
  refine ⟨_,EqE.norm3' _ q k (EqE.refl _ C),?_⟩
  intro p hp u e
  let : Fact p.Prime := ⟨hp⟩
  apply supported_eval S e
  by_cases g : (p:ℤ)∣R.norm
  · right
    have z : EqE p 1 S := ⟨by simpa [S] using s p hp u g,
      by simpa [S] using (l p hp u g).sub_right 1⟩
    intro w
    have w' := z.norm.dvd_iff.mpr w
    rw [map_one] at w'
    exact (Nat.prime_iff_prime_int.mp hp).not_unit (isUnit_of_dvd_one w')
  exact .inl g

#print axioms supported_eval
#print axioms first

end Solid

end ThreeCubesResearch.NX
