import Dec28OrientAll
import Dec27MxChoice

/-! Prescribe a different linear value at each of three coprime factors. -/
namespace ThreeCubesResearch.ResidualTransfer

open EisensteinResidual QuadraticAlgebra

open GUCone.Approx

variable {m a b c X Z u v w : ℤ}

structure Partition (m a b c : ℤ) : Prop where
  eq : m=a*b*c
  ab : IsCoprime a b
  abc : IsCoprime (a*b) c

theorem Partition.three (h : Partition m a b c) (su : IsCoprime m (X+Z))
    (xu : IsCoprime m X) (zu : IsCoprime m Z)
    (hu : IsCoprime m u) (hv : IsCoprime m v) (hw : IsCoprime m w) :
    ∃ t : ℤ, IsCoprime m t ∧ (X+Z)*t ≡ u [ZMOD a] ∧
      X*t ≡ v [ZMOD b] ∧ Z*t ≡ w [ZMOD c] := by
  obtain ⟨U,cu,eu⟩ := unit_res su hu
  obtain ⟨V,cv,ev⟩ := unit_res xu hv
  obtain ⟨W,cw,ew⟩ := unit_res zu hw
  obtain ⟨R,er,es⟩ := crt h.ab U V
  obtain ⟨t,ef,eg⟩ := crt h.abc R W
  have du : a∣m := h.eq.symm ▸ dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have dv : b∣m := h.eq.symm ▸ dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have dw : c∣m := h.eq.symm ▸ dvd_mul_left ..
  have ta := (ef.of_dvd (dvd_mul_right ..)).trans er
  have tb := (ef.of_dvd (dvd_mul_left ..)).trans es
  have uc := cop_mod (cu.of_isCoprime_of_dvd_left du) ta.symm
  have vc := cop_mod (cv.of_isCoprime_of_dvd_left dv) tb.symm
  have wc := cop_mod (cw.of_isCoprime_of_dvd_left dw) eg.symm
  exact ⟨t,by rw [h.eq];exact (uc.mul_left vc).mul_left wc,
    (ta.mul_left _).trans (eu.of_dvd du),(tb.mul_left _).trans (ev.of_dvd dv),
    (eg.mul_left _).trans (ew.of_dvd dw)⟩

#print axioms Partition.three

end ThreeCubesResearch.ResidualTransfer
