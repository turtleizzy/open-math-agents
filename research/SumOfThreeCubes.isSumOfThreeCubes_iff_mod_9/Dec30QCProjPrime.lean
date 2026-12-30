import Dec30QCSolidPath
import Dec30QCSolidPerturb

/-! A collision-free twist line gives primitive coefficients at its base point. -/
namespace ThreeCubesResearch.QC

namespace Proj

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary
open Flag.Solid

theorem primitive {n x β : Eis} {u v : Vec Eis} {q : ℤ → Eis}
    (hβ : β ≠ 0) (hx : β ∣ n-x^3)
    (h : ∀ i, N n (shift u i v)=q i*β)
    (e : ∀ i, β ∣ ev x (shift u i v)) (s : Separates q) :
    IsCoprime (q 0).re (q 0).im := by
  have zero : shift u 0 v=u := by simp [shift]
  have hu : β ∣ ev x u := by simpa only [zero] using e 0
  have hv : β ∣ ev x v := by
    rw [show ev x v=ev x (shift u 1 v)-ev x u by
      simp only [ev,shift,Int.cast_one]; ring]
    exact dvd_sub (e 1) hu
  have h₀ : N n u=q 0*β := by simpa only [zero] using h 0
  apply Line.pair_cop
  intro p hp a b
  have d : (((p:ℤ):Eis)) ∣ q 0 := components.mpr
    ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp a,(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp b⟩
  have dd := cast_norm d
  have e' := (s p hp ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans dd)).2
  obtain ⟨r,hr⟩ := perturb p hx hu hv h₀
  have t := mul_right_cancel₀ hβ ((h p).symm.trans hr)
  exact e' ⟨dd,cast_norm (m:=p) (by rw [t]; exact dvd_add d (dvd_mul_right _ _))⟩

theorem real_dvd {a v : ℤ} {q : Eis} (hg : IsCoprime q.re q.im)
    (hc : IsCoprime a q.norm) (h : star q ∣ (a:Eis)*v) : q.norm ∣ v := by
  obtain ⟨u,hu⟩ := h
  have e : (a:Eis)*v*q=(q.norm:Eis)*u := by
    rw [hu,NormGrid.norm_eis]
    ring
  have h₁ : q.norm ∣ a*v*q.re := ⟨u.re,by simpa [re_mul] using congrArg re e⟩
  have h₂ : q.norm ∣ a*v*q.im := ⟨u.im,by simpa [im_mul,re_mul] using congrArg im e⟩
  apply hc.symm.dvd_of_dvd_mul_left
  obtain ⟨r,s,g⟩ := hg
  rw [show a*v=r*(a*v*q.re)+s*(a*v*q.im) by linear_combination -(a*v)*g]
  exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)

#print axioms primitive
#print axioms real_dvd

end Proj

end ThreeCubesResearch.QC
