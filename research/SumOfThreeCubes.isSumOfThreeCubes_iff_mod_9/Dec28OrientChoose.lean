import Dec28OrientSupply

/-! Choose one cofactor before all future divisors, accuracies and heights. -/
namespace ThreeCubesResearch.ResidualTransfer

open EisensteinResidual QuadraticAlgebra

variable {P Q M N m : ℕ} {b K : ℤ}

def AllFans (b : ℤ) (Q M m : ℕ) (d : ℤ) :=
  ∀ (k : ℕ) (T L : ℤ), 1≤T → ∃ Y H : ℤ, L<Y ∧
    ExactPart M m H ∧ Fan b Q M m k Y d T H

theorem Reserve.all_fans (s : Reserve b Q M K) (r : Range b P M)
    (le : P≤Q) (r' : Range b Q N) (dv : M∣N) (h : Level b)
    (ga : Good b Q m) (ca : IsCoprime K (m:ℤ)) :
    ∃ d : ℤ, 0<d ∧ d≤K ∧ AllFans b Q M m d := by
  let R (d i : ℤ) := 0<d ∧ d≤K ∧ ∃ Y H : ℤ, i<Y ∧
    ExactPart M m H ∧ Fan b Q M m i.natAbs Y d i H
  have sel (L : ℤ) : ∃ d i : ℤ, 0<d ∧ d≤K ∧ L < i ∧ R d i := by
    let i := max 0 L+1
    obtain ⟨d,Y,H,hd,hy,hH,w⟩ := s.fan r le r' dv h ga ca
      (show 1 ≤ i by unfold i;omega) i.natAbs i
    obtain ⟨_,hc,_⟩ := w 0 1 ⟨0,1,by ring⟩ 1
    exact ⟨d,i,hc.cofactor.pos,Int.le_of_dvd s.good.pos hd,by unfold i;omega,hc.cofactor.pos,Int.le_of_dvd s.good.pos hd,Y,H,hy,hH,w⟩
  obtain ⟨d,w⟩ := frequent sel
  obtain ⟨_,_,dp,dk,_⟩ := w 0
  refine ⟨d,dp,dk,?_⟩
  intro k T L ht
  obtain ⟨i,hi,_,_,Y,H,hy,hH,v⟩ := w (max (max T L) k)
  refine ⟨Y,H,by omega,hH,?_⟩
  intro F t ct D
  obtain ⟨C,hc,nc,dc,e,z⟩ := v F t ct D
  refine ⟨C,hc,nc,dc,e.of_dvd (pow_dvd_pow _ (by omega)),?_⟩
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by omega : 0≤T) (by omega : T ≤ i) 2) (sq_nonneg _)).trans z

theorem choose_fans (r : Range b P M) (h : Level b) :
    ∃ (d : ℤ) (R Q : ℕ), 0<d ∧ P≤Q ∧ Q≤R ∧ ∀ m : ℕ, Good b R m →
      ∃ j : ℕ, Good b R j ∧ m∣j ∧ AllFans b Q M j d := by
  obtain ⟨Q,N,pq,dv,r',K,s⟩ := reserve r
  let R := max Q K.natAbs
  have sel (m : ℕ) (g : Good b R m) : ∃ d : ℤ, 0<d ∧ d≤K ∧ AllFans b Q M m d :=
    s.all_fans r pq r' dv h (g.weaken (le_max_left ..))
      (g.separate s.good.pos.ne' (le_max_right ..))
  obtain ⟨d,dp,_,w⟩ := directed_choice sel
  exact ⟨d,R,Q,dp,pq,le_max_left ..,w⟩

#print axioms choose_fans

end ThreeCubesResearch.ResidualTransfer
