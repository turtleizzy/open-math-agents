import Dec27TransferDirect

/-! One cofactor for every precision and direction at a prescribed exact divisor. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P Q M N k m j : ℕ} {b Y d T H K : ℤ} {A : Eis}

def AllPowers (b : ℤ) (Q M m : ℕ) (d : ℤ) (A : Eis) :=
  ∀ (k : ℕ) (T L : ℤ), 1≤T → ∃ Y H : ℤ, L<Y ∧
    (∃ w : ℤ, H=m*w ∧ IsCoprime (m:ℤ) w) ∧ Spectrum b Q M m k Y d T H A

theorem Reserve.all_powers (s : Reserve b Q M K) (r : Range b P M)
    (le : P≤Q) (r' : Range b Q N) (dv : M∣N) (h : Level b)
    (ga : Good b Q m) (ca : IsCoprime K (m:ℤ)) (pa : Primitive A) (na : A.norm=m) :
    ∃ d : ℤ, 0<d ∧ d≤K ∧ AllPowers b Q M m d A := by
  let R (d i : ℤ) := 0<d ∧ d≤K ∧ ∃ Y H : ℤ, i<Y ∧
    (∃ w : ℤ, H=m*w ∧ IsCoprime (m:ℤ) w) ∧ Spectrum b Q M m i.natAbs Y d i H A
  have sel (L : ℤ) : ∃ d i : ℤ, 0<d ∧ d≤K ∧ L < i ∧ R d i := by
    let i := max 0 L+1
    obtain ⟨d,Y,H,hd,hy,hH,w⟩ := s.spectrum r le r' dv h ga ca pa na
      (show 1 ≤ i by unfold i;omega) i.natAbs i
    obtain ⟨_,hc,_⟩ := w 1 ⟨0,1,by ring⟩ 1
    exact ⟨d,i,hc.cofactor.pos,Int.le_of_dvd s.good.pos hd,by unfold i;omega,hc.cofactor.pos,Int.le_of_dvd s.good.pos hd,Y,H,hy,hH,w⟩
  obtain ⟨d,w⟩ := frequent sel
  obtain ⟨_,_,dp,dk,_⟩ := w 0
  refine ⟨d,dp,dk,?_⟩
  intro k T L ht
  obtain ⟨i,hi,_,_,Y,H,hy,hH,v⟩ := w (max (max T L) k)
  refine ⟨Y,H,by omega,hH,?_⟩
  intro t ct D
  obtain ⟨C,hc,nc,dc,e,z⟩ := v t ct D
  refine ⟨C,hc,nc,dc,e.of_dvd (pow_dvd_pow _ (by omega)),?_⟩
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by omega : 0≤T) (by omega : T ≤ i) 2) (sq_nonneg _)).trans z

#print axioms Reserve.all_powers

end ThreeCubesResearch.ResidualTransfer
