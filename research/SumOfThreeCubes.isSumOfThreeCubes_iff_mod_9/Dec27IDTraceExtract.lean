import Mathlib
import Dec26GridQuadratic

/-! Extract the entire cubic power from one side of an Eisenstein factor. -/
namespace ThreeCubesResearch.IDTrace
open EisensteinResidual QuadraticAlgebra

variable {R B P x : ℤ} {Z U V : Eis}

def angle (P R x : ℤ) : Eis := ⟨2*P+1+x*R,P+2*x*R⟩

theorem angle_bezout (P R x : ℤ) :
    (⟨1,1⟩:Eis)*angle P R x+(⟨0,-1⟩:Eis)*star (angle P R x)
      +((3*x:ℤ):Eis)*R=1 := by
  ext <;> simp [angle,re_mul,im_mul] <;> ring

private theorem side (h1 : U∣Z) (h2 : U∣(R:Eis))
    (h : ∃ a b c : Eis, a*Z+b*star Z+c*R=1) : IsCoprime U (star Z) := by
  obtain ⟨v,hv⟩ := h1
  obtain ⟨w,hw⟩ := h2
  obtain ⟨a,b,c,he⟩ := h
  refine ⟨a*v+c*w,b,?_⟩
  linear_combination he-a*hv-c*hw

private theorem side_norm (h1 : U∣Z) (h2 : U∣(R:Eis))
    (h : IsCoprime U (star Z)) : U.norm∣R := by
  obtain ⟨v,hv⟩ := h1
  have hu : star U ∣ star Z := ⟨star v,by rw [hv,star_mul,mul_comm]⟩
  have hd : star U ∣ (R:Eis) := by
    obtain ⟨w,hw⟩ := h2
    exact ⟨star w,by simpa [mul_comm] using congrArg star hw⟩
  apply NormGrid.cast_dvd
  rw [NormGrid.norm_eis]
  exact (h.of_isCoprime_of_dvd_right hu).mul_dvd h2 hd

private theorem norms (hr : 0<R) (h : (R:Eis)=U*V)
    (hu : U.norm∣R) (hv : V.norm∣R) : U.norm=R := by
  have e : R^2=U.norm*V.norm := by
    rw [←map_mul,←h,norm_formula];simp
  have hm := Int.le_of_dvd hr hu
  have hn := Int.le_of_dvd hr hv
  have hv' := EisensteinResidual.norm_nonneg V
  have hu' := EisensteinResidual.norm_nonneg U
  nlinarith [mul_nonneg hu' (sub_nonneg.mpr hn)]

theorem extract (hr : 0<R) (h : ∃ a b c : Eis, a*Z+b*star Z+c*R=1)
    (hZ : Z.norm=B*R^3) : ∃ U C : Eis, U.norm=R ∧ C.norm=B ∧ Z=U^3*C := by
  have hd3 : (R:Eis)^3 ∣ Z*star Z := by
    rw [←NormGrid.norm_eis,hZ,Int.cast_mul,Int.cast_pow]
    exact dvd_mul_left _ _
  obtain ⟨U,V,hu,hv,he⟩ := exists_dvd_and_dvd_of_dvd_mul
    ((dvd_pow_self (R:Eis) (by decide : 3≠0)).trans hd3)
  have hu' : U∣(R:Eis) := ⟨V,he⟩
  have hv' : V∣(R:Eis) := ⟨U,by rw [he,mul_comm]⟩
  have hstar : ∃ a b c : Eis, a*star Z+b*star (star Z)+c*R=1 := by
    obtain ⟨a,b,c,h⟩ := h
    exact ⟨b,a,c,by rw [star_star,add_comm (b*star Z)];exact h⟩
  have hc := side hu hu' h
  have hn := norms hr he (side_norm hu hu' hc) (side_norm hv hv' (side hv hv' hstar))
  obtain ⟨C,hC⟩ := (hc.pow_left (m:=3)).dvd_of_dvd_mul_right
    ((pow_dvd_pow_of_dvd hu' 3).trans hd3)
  refine ⟨U,C,hn,?_,hC⟩
  apply mul_right_cancel₀ (pow_ne_zero 3 hr.ne')
  rw [←hZ,hC,map_mul,map_pow,hn,mul_comm]

theorem angle_norm (P R x : ℤ) :
    4*(angle P R x).norm=(3*P+2)^2+3*(P+2*x*R)^2 := by
  rw [norm_formula]
  simp only [angle]
  ring

#print axioms extract
#print axioms angle_norm
end ThreeCubesResearch.IDTrace
