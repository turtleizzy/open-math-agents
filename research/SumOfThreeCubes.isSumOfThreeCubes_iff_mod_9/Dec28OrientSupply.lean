import Dec28OrientFan

/-! The prescribed divisor occurs with bounded extra multiplicity independent of the precision. -/
namespace ThreeCubesResearch.ResidualTransfer

open EisensteinResidual QuadraticAlgebra

variable {P Q M N j k : ℕ} {b d T K H : ℤ}

def ExactPart (M j : ℕ) (H : ℤ) :=
  ∃ w : ℤ, H=(j:ℤ)^cycleBound M*w ∧ IsCoprime (j:ℤ) w

theorem ExactPart.dvd (h : ExactPart M j H) : (j:ℤ)∣H := by
  obtain ⟨w,rfl,_⟩ := h
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (cycleBound_pos M).ne') w

theorem Reserve.fan (s : Reserve b Q M K) (r : Range b P M)
    (le : P≤Q) (r' : Range b Q N) (dv : M∣N) (h : Level b)
    (g : Good b Q j) (cj : IsCoprime K (j:ℤ))
    (ht : 1≤T) (k : ℕ) (L : ℤ) :
    ∃ d Y H : ℤ, d∣K ∧ L<Y ∧ ExactPart M j H ∧ Fan b Q M j k Y d T H := by
  obtain ⟨A,a⟩ := active_factor r (g.weaken le)
  have ca : IsCoprime K A.norm := by rw [a.norm];exact cj.pow_right
  obtain ⟨B,gb,pb,w⟩ := aim_supply r (g.weaken le) ht k (max Q (K*A.norm).natAbs)
  have cp := gb.separate (mul_ne_zero s.good.pos.ne' (a.good g).pos.ne') (le_max_right ..)
  have cb := cp.of_mul_left_right
  have ba : IsCoprime B.norm A.norm := cb.symm
  have good : Good b Q (B*A).norm := by
    rw [map_mul];exact (gb.weaken (le_max_left ..)).mul (a.good g)
  have ck : IsCoprime K (B*A).norm := by rw [map_mul];exact cp.of_mul_left_left.mul_right ca
  obtain ⟨d,Y,hd,hy,V,cv,hc⟩ := s.clean r' dv h good (pb.mul a.primitive ba) ck L
  refine ⟨d,Y,_,hd,hy,?_,a.fan w ba cv hc⟩
  rw [map_mul] at cv
  refine ⟨B.norm*V.norm,?_,(cb.mul_right cv.of_mul_left_right).of_isCoprime_of_dvd_left a.dvd⟩
  rw [map_mul,map_mul,a.norm]
  ring

#print axioms Reserve.fan

end ThreeCubesResearch.ResidualTransfer
