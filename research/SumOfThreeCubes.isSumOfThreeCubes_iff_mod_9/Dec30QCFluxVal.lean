import Dec30QCFluxScale

/-! Substitution of a scaled formal parameter into the polynomial connection. -/
namespace ThreeCubesResearch.QC

namespace Flux
open PowerSeries
open ICN.Thue (S ZS O ι ix coeff_O coeff_ι mem_O div_integral)
noncomputable section

local notation "δ" => PowerSeries.derivative ℚ


variable {l m a : ℚ} {r v w : S}

def scaled (a : ℚ) : Poly →+* Poly :=
  Polynomial.compRingHom (Polynomial.C a*Polynomial.X)

def val (a : ℚ) : Poly →+* S :=
  Polynomial.coeToPowerSeries.ringHom.comp (scaled a)

theorem val_def (a : ℚ) (P : Poly) : val a P = (scaled a P:S) := rfl

theorem val_X (a : ℚ) : val a Polynomial.X=C a*X := by
  have e : scaled a Polynomial.X=Polynomial.C a*Polynomial.X := Polynomial.X_comp
  rw [val_def,e]
  change Polynomial.coeToPowerSeries.ringHom (Polynomial.C a*Polynomial.X:Poly) = _
  rw [map_mul,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C,
    Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X]

theorem val_C (a l : ℚ) : val a (Polynomial.C l)=C l := by
  have e : scaled a (Polynomial.C l)=Polynomial.C l := Polynomial.C_comp
  rw [val_def,e,Polynomial.coe_C]

theorem val_der (a : ℚ) (P : Poly) :
    δ (val a P) = C a*val a (Polynomial.derivative P) := by
  rw [val_def,PowerSeries.derivative_coe]
  have h : Polynomial.derivative (scaled a P) =
      Polynomial.C a*scaled a (Polynomial.derivative P) := by
    change Polynomial.derivative (P.comp (Polynomial.C a*Polynomial.X)) =
      Polynomial.C a*(Polynomial.derivative P).comp _
    rw [Polynomial.derivative_comp,Polynomial.derivative_mul,Polynomial.derivative_C,
      Polynomial.derivative_X,zero_mul,zero_add,mul_one]
  rw [h]
  change Polynomial.coeToPowerSeries.ringHom (Polynomial.C a*scaled a (Polynomial.derivative P)) = _
  rw [map_mul,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C]
  rfl

theorem val_D (a l m : ℚ) : val a (D l m)=discr (C l) (C m) (C a*X) := by
  unfold D discr
  simp only [map_add,map_sub,map_mul,map_ofNat,map_one,map_pow,val_C,val_X]

theorem val_U (a l m : ℚ) : val a (U l m)=con0 (C l) (C m) (C a*X) := by
  unfold U con0
  simp only [map_add,map_sub,map_mul,map_ofNat,map_one,map_pow,val_C,val_X]

theorem val_V (a l m : ℚ) : val a (V l m)=con1 (C l) (C m) (C a*X) := by
  unfold V con1
  simp only [map_add,map_sub,map_mul,map_ofNat,map_one,map_pow,val_C,val_X]

theorem val_W (a l m : ℚ) : val a (W l m)=con2 (C l) (C m) (C a*X) := by
  unfold W con2
  simp only [map_add,map_sub,map_mul,map_ofNat,map_one,map_pow,val_C,val_X]

theorem val_B (a l m : ℚ) : val a (B l m)=coeff0 (C l) (C m) (C a*X) := by
  unfold B coeff0
  simp only [map_add,map_sub,map_mul,map_ofNat,map_one,map_pow,val_C,val_X]


theorem val_der_D (a l m : ℚ) :
    δ (val a (D l m)) = C a*(2*(2*val a (B l m) - val a (V l m))) := by
  simp only [val_der,trace,map_mul,map_sub,map_ofNat]

theorem Scale.den_mem (s : Scale l m a) : C a*val a (D l m)∈O := by
  rw [val_D]
  exact s.den

#print axioms val_der
#print axioms val_der_D

end
end Flux

end ThreeCubesResearch.QC
