import Dec27IDTraceGoal

/-! A determinant attached to an Eisenstein transfer. -/
namespace ThreeCubesResearch.IDTrace
open EisensteinResidual QuadraticAlgebra

def det (R H g : ℤ) := R^3+9*H*g

def X₀ (R H g h : ℤ) := R^3-9*H*(g-h)
def Y₀ (R H g : ℤ) := 3*R*(g+3*H^2)
def Z₀ (R H g h : ℤ) := 3*R*(g-h-3*H^2)

variable {n x d A B R P g h H : ℤ} {U C D : Eis}

theorem det_ne (r : R≡1 [ZMOD 3]) (H g : ℤ) : det R H g≠0 := by
  have h : det R H g≡1 [ZMOD 3] := by
    obtain ⟨w,hw⟩ := r.symm.dvd
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-3*(w+3*w^2+3*w^3+H*g),?_⟩
    rw [det,show R=3*w+1 by omega]
    ring
  intro e
  rw [e] at h
  exact (by decide : ¬(0:ℤ)≡1 [ZMOD 3]) h

theorem cube_direction (e : g^2-g*h+h^2=R^3*H) :
    X₀ R H g h ^3 + Y₀ R H g ^3 + Z₀ R H g h ^3 = det R H g ^3 := by
  unfold X₀ Y₀ Z₀ det
  linear_combination 27*(R^3-27*H^3)*(2*g-h)*e

theorem gap_norm (e : g^2-g*h+h^2=R^3*H) :
    (2*R^3-det R H g)^2+9*g*(2*h-g)^2=(det R H g)^2-27*g^3 := by
  unfold det
  linear_combination 36*g*e

theorem Data.unit (h : Data n x A R P U C) : R≡1 [ZMOD 3] := by
  have hU : ¬3∣R := by
    intro hr
    obtain ⟨i,hi⟩ := hr
    have hZ : (angle P R x).norm=C.norm*R^3 := by rw [h.image,map_mul,map_pow,h.power,mul_comm]
    have e := angle_norm P R x
    rw [hZ,hi] at e
    let u := 36*C.norm*i^3-3*P^2-4*P-(P+2*x*(3*i))^2
    have hu : 3*u=4 := by dsimp [u];linear_combination e
    omega
  have hnon : ¬ (U.re:ZMod 3)^2-U.re*U.im+U.im^2=0 := by
    rw [←h.power,norm_formula] at hU
    have he := mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hU
    push_cast at he
    exact he
  rw [←h.power,norm_formula]
  apply (ZMod.intCast_eq_intCast_iff _ _ 3).mp
  push_cast
  exact (show ∀ a b : ZMod 3, a^2-a*b+b^2≠0 → a^2-a*b+b^2=1 by decide) _ _ hnon

theorem Data.key {h' : ℤ} (h : Data n x A R P U C)
    (e : proj ((U^3+radial D)*C)=1) (hg : (U^3*star D).re=g)
    (hh : (U^3*star D).im=h') (hH : D.norm=H) :
    A*det R H g=H*((2*g-h')*(3*P+1)-g-h') := by
  let W := D*C
  have ht : (R^3:Eis)*W=star (U^3*star D)*angle P R x := by
    rw [h.image,star_mul,star_star,←h.power,NormGrid.norm_eis,star_pow]
    unfold W
    ring
  rw [show U^3*star D=⟨g,h'⟩ from QuadraticAlgebra.ext hg hh,
    ←Int.cast_pow,QuadraticAlgebra.ext_iff] at ht
  have hr := ht.1
  have hi := ht.2
  have hb : H*(W.re+W.im)=A := by rw [←hH];exact (h.align D).mp e
  simp only [re_mul,im_mul,star_mk,angle,re_intCast,im_intCast,Int.cast_id] at hr hi
  unfold det
  linear_combination -R^3*hb+H*hr+H*hi+3*H*g*h.base

#print axioms det_ne
#print axioms cube_direction
#print axioms Data.unit
#print axioms Data.key
end ThreeCubesResearch.IDTrace
