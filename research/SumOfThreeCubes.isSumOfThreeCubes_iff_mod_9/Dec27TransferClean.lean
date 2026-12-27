import Dec27TransferSharp

/-! Primitive representatives with norm coprime to the coefficient. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P Q M N : ℕ} {K b Y d : ℤ} {B C : Eis}

structure Clean (b : ℤ) (P M : ℕ) (Y d : ℤ) (C : Eis) : Prop extends Marked b P M Y d C where
  primitive : Primitive C
  coprime : IsCoprime d C.norm

theorem Input.weaken (h : Input b Y Q) (le : P≤Q) : Input b Y P :=
  ⟨h.level,h.residual.weaken le,h.atThree,h.atB,h.atSeven,h.atNine⟩

theorem Clean.weaken (h : Clean b Q M Y d C) (le : P≤Q) : Clean b P M Y d C :=
  ⟨⟨h.input.weaken le,h.cofactor.weaken le,h.factor.weaken le,h.eq,h.mark⟩,
    h.primitive,h.coprime⟩

theorem Reserve.clean (s : Reserve b P M K) (r : Range b P N) (dv : M∣N) (h : Level b)
    (hb : Good b P B.norm) (pb : Primitive B) (ck : IsCoprime K B.norm) (L : ℤ) :
    ∃ d Y : ℤ, d∣K ∧ L<Y ∧ ∃ A : Eis, IsCoprime B.norm A.norm ∧ Clean b P M Y d (B*A) := by
  obtain ⟨Y,w,hl,g,hey,_,cp,gw⟩ := sharp_input r h (s.good.mul hb) L
  obtain ⟨V,hv,pv⟩ := gw.primitive
  rw [←hv] at cp hey gw
  have cbv := cp.of_isCoprime_of_dvd_left (dvd_mul_left _ _)
  have ckv := cp.of_isCoprime_of_dvd_left (dvd_mul_right _ _)
  have gbv : Good b P (B*V).norm := by rw [map_mul];exact hb.mul gw
  obtain ⟨H,gh,eh⟩ := g.realize r
  obtain ⟨U,d,hk,cu,pu,gu,hu⟩ := s.correct r dv gbv gh
  have dd : d∣K := ⟨U.norm,by rw [hk,mul_comm]⟩
  have du : U.norm∣K := ⟨d,hk⟩
  have cuv := ckv.of_isCoprime_of_dvd_left du
  have cbu := ck.symm.of_isCoprime_of_dvd_right du
  have cdv := ckv.of_isCoprime_of_dvd_left dd
  have cdb := ck.of_isCoprime_of_dvd_left dd
  have cvu : IsCoprime B.norm (V*U).norm := by rw [map_mul];exact cbv.mul_right cbu
  have gd := s.good.quotient gu.pos hk
  have gc : Good b P (B*(V*U)).norm := by rw [map_mul,map_mul];exact hb.mul (gw.mul gu)
  have eq : Y^3-b=d*(B*(V*U)).norm := by rw [hey,hk,map_mul,map_mul];ring
  have pc := pb.mul (pv.mul pu cuv.symm) cvu
  refine ⟨d,Y,dd,hl,V*U,cvu,⟨g,gd,gc,eq,?_⟩,pc,?_⟩
  · have e := hu.f.trans (eh.of_dvd (by exact_mod_cast dv : (M:ℤ)∣N))
    rw [mul_assoc,f_eq,eq,mul_comm _ (B*(V*U)).norm,mul_comm d] at e
    have co := (gc.coprime r).of_isCoprime_of_dvd_left (by exact_mod_cast dv : (M:ℤ)∣N)
    exact cancel_mod co e
  rw [map_mul,map_mul]
  exact cdb.mul_right (cdv.mul_right cu.symm)

#print axioms Reserve.clean

end ThreeCubesResearch.ResidualTransfer
