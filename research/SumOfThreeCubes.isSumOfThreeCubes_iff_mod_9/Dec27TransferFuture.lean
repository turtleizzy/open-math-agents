import Dec27TransferAllPowers

/-! The same cofactor suffices for every later divisor request. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P M : ℕ} {b : ℤ}

theorem all_spectra (r : Range b P M) (h : Level b) :
    ∃ (d : ℤ) (R Q : ℕ), 0<d ∧ P≤Q ∧ Q≤R ∧
      ∀ m : ℕ, Good b R m → ∀ (k : ℕ) (T L : ℤ), 1≤T →
        ∃ Y H : ℤ, L<Y ∧ (m:ℤ)∣H ∧ ∃ A : Eis, Spectrum b Q M m k Y d T H A := by
  obtain ⟨Q,N,pq,dv,r',K,s⟩ := reserve r
  let R := max Q K.natAbs
  let f (d : ℤ) (m : ℕ) := ∃ A : Eis, AllPowers b Q M m d A
  have sel (m : ℕ) (g : Good b R m) : ∃ d : ℤ, 0<d ∧ d≤K ∧ f d m := by
    have cp := g.separate s.good.pos.ne' (le_max_right ..)
    obtain ⟨A,na,pa⟩ := g.primitive
    obtain ⟨d,dp,dk,h⟩ := s.all_powers r pq r' dv h (g.weaken (le_max_left ..)) cp pa na
    exact ⟨d,dp,dk,A,h⟩
  obtain ⟨d,dp,_,fd⟩ := directed_choice sel
  refine ⟨d,R,Q,dp,pq,le_max_left ..,?_⟩
  intro m g k T L ht
  obtain ⟨j,gj,mj,A,w⟩ := fd m g
  obtain ⟨Y,H,hy,⟨v,ev,_⟩,s⟩ := w k T L ht
  exact ⟨Y,H,hy,(show (m:ℤ)∣j by exact_mod_cast mj).trans ⟨v,ev⟩,A,
    s.reduce (by have := gj.pos;omega) mj⟩

#print axioms all_spectra

end ThreeCubesResearch.ResidualTransfer
