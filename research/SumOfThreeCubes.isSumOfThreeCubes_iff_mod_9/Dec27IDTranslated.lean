import Dec27IDHesse
import EisensteinResidual

/-! A translated Eisenstein pair on a Hesse incidence. -/

namespace ThreeCubesResearch.IDTranslated

open EisensteinResidual QuadraticAlgebra

def ell (A : Eis) : ℤ := A.re + A.im

variable {n S D L : ℤ} {A B γ β W : Eis}

theorem translated_level (h : D^3 - n*L^3 - 3*S*D*L = 1)
    (hL : B.norm = L) (h0 : L ≠ 0) (hw : W = B^3*γ)
    (hr : W.re = S*L-1) (hi : W.im = -D-1) :
    n = S^3-γ.norm*(ell W+3) := by
  have hn : W.norm = L^3*γ.norm := by rw [hw,map_mul,map_pow,hL]
  have hq := IDHesse.split h
  have hh : (S*L)^2+(D-1)*S*L+D^2+D+1 = W.norm := by
    rw [norm_formula,hr,hi]
    ring
  rw [hh,hn] at hq
  apply mul_left_cancel₀ (pow_ne_zero 3 h0)
  unfold ell
  rw [hr,hi]
  linear_combination -hq

theorem finish (he : n = S^3-γ.norm*(ell W+3)) (hg : γ = star A*β)
    (ht : ell (A^3*γ-W) = 3) :
    (-(A^2*β).re)^3 + (-(A^2*β).im)^3 + S^3 = n := by
  have h : A^3*γ = algebraMap ℤ Eis A.norm * (A^2*β) := by
    rw [algebraMap_norm_eq_mul_star,hg]
    ring
  have hb : A.norm * ell (A^2*β) = ell W+3 := by
    rw [h] at ht
    simp [ell,re_mul,im_mul] at ht ⊢
    linear_combination ht
  have hx : (A^2*β).norm = γ.norm*A.norm := by
    rw [hg,map_mul,map_pow,map_mul]
    rw [show (star A).norm = A.norm by simp]
    ring
  rw [norm_formula] at hx
  unfold ell at he hb
  linear_combination -he - γ.norm*hb - ((A^2*β).re+(A^2*β).im)*hx

#print axioms translated_level
#print axioms finish

end ThreeCubesResearch.IDTranslated
