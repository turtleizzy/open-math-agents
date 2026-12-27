import Dec27TransferAimSupply

/-! One residual, with every unit sum class and approximations to every axis. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {Q M m N k : ℕ} {Y d b K T L H : ℤ} {A : Eis}

def Spectrum (b : ℤ) (Q M m k : ℕ) (Y d T H : ℤ) (A : Eis) :=
  ∀ t : ℤ, IsCoprime (m:ℤ) t → ∀ D : Eis, ∃ C : Eis, Clean b Q M Y d C ∧
    C.norm=H ∧ A∣C ∧ ell C ≡ t [ZMOD (m:ℤ)^(k+1)] ∧ T^2*ell (C*D)^2≤H*D.norm

theorem Reserve.spectrum {P : ℕ} (s : Reserve b Q M K) (r : Range b P M)
    (le : P≤Q) (r' : Range b Q N) (dv : M∣N) (h : Level b)
    (ga : Good b Q m) (ca : IsCoprime K (m:ℤ)) (pa : Primitive A) (na : A.norm=m)
    (ht : 1≤T) (k : ℕ) (L : ℤ) :
    ∃ d Y H : ℤ, d∣K ∧ L<Y ∧ (∃ w : ℤ, H=m*w ∧ IsCoprime (m:ℤ) w) ∧
      Spectrum b Q M m k Y d T H A := by
  obtain ⟨B,gb,pb,ab⟩ := aim_supply r (ga.weaken le) ht k (max Q (K*(m:ℤ)).natAbs)
  have cp := gb.separate (mul_ne_zero s.good.pos.ne' ga.pos.ne') (le_max_right ..)
  have cb := cp.of_mul_left_right
  have cba : IsCoprime B.norm A.norm := by rw [na];exact cb.symm
  have g : Good b Q (B*A).norm := by rw [map_mul,na];exact (gb.weaken (le_max_left ..)).mul ga
  have c : IsCoprime K (B*A).norm := by rw [map_mul,na];exact cp.of_mul_left_left.mul_right ca
  obtain ⟨d,Y,hd,hy,V,cv,hc⟩ := s.clean r' dv h g (pb.mul pa cba) c L
  rw [map_mul,na] at cv
  rw [mul_assoc] at hc
  have cc : IsCoprime B.norm (A*V).norm := by rw [map_mul];exact cba.mul_right cv.of_mul_left_left
  let H := (B*(A*V)).norm
  have e : H=m*(B.norm*V.norm) := by unfold H;rw [map_mul,map_mul,na];ring
  have dh : (m:ℤ)∣H := ⟨_,e⟩
  refine ⟨d,Y,H,hd,hy,⟨_,e,cb.mul_right cv.of_mul_left_right⟩,?_⟩
  intro t ct D
  obtain ⟨R,hr,er,hh⟩ := ab _ hc.primitive dh t ct D
  exact ⟨R*(A*V),hc.change cc hr,by unfold H;simp only [map_mul,hr.norm],
    dvd_mul_of_dvd_right (dvd_mul_right _ _) _,er,hh⟩

#print axioms Reserve.spectrum

end ThreeCubesResearch.ResidualTransfer
