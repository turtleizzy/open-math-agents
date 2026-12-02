import CubicGapExceptionalApproximation
import Mathlib

/-! An affine rational base point of the smooth conic can be shifted
away from every local tangent being prescribed. This removes the tangent
restriction from simultaneous approximation in projective open windows. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalConicBase
open CubicGapExceptionalContraction CubicGapExceptionalParametrization
variable {K : Type*} [Field K]

theorem nonradical (a b d c : K) (n : a*d-b^2≠0) (cn : c≠0) (P : Fin 3→K) (nz : ∃i,P i≠0) :
    ∃ Y : Fin 3→K, bil a b d c P Y≠0 := by
  by_contra! bad
  have f := bad ![1,0,0]
  have g := bad ![0,1,0]
  have h := bad ![0,0,1]
  simp [bil] at f g h
  have u : (a*d-b^2)*P 0=0 := by linear_combination d*f-b*g
  have v : (a*d-b^2)*P 1=0 := by linear_combination a*g-b*f
  obtain ⟨i,ne⟩ := nz
  fin_cases i
  · exact ne ((mul_eq_zero.mp u).resolve_left n)
  · exact ne ((mul_eq_zero.mp v).resolve_left n)
  · exact ne (h.resolve_left cn)

theorem choose (a b d c : K) (n : a*d-b^2≠0) (cn : c≠0) (two : (2:K)≠0)
    (P X : Fin 3→K) (pn : P 2≠0) (on : conic a b d c P=0) (xn : ∃i,X i≠0) :
    ∃ Y : Fin 3→K, bil a b d c (project a b d c P Y) X≠0 := by
  have id (Y : Fin 3→K) : bil a b d c (project a b d c P Y) X=
      conic a b d c Y*bil a b d c P X-2*bil a b d c P Y*bil a b d c X Y := by
    dsimp [project,bil]; ring
  by_cases t : bil a b d c P X≠0
  · let Y : Fin 3→K := ![-(b*P 0+d*P 1),a*P 0+b*P 1,0]
    have eqn : conic a b d c Y=(a*d-b^2)*c*(P 2)^2 := by
      dsimp [conic,Y] at on ⊢; linear_combination (a*d-b^2)*on
    have orth : bil a b d c P Y=0 := by dsimp [bil,Y]; ring
    exact ⟨Y,by rw [id,orth,mul_zero,zero_mul,sub_zero,eqn]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero n cn) (pow_ne_zero 2 pn)) t⟩
  obtain ⟨U,pu⟩ := nonradical a b d c n cn P ⟨2,pn⟩
  obtain ⟨V,xv⟩ := nonradical a b d c n cn X xn
  have pass (Y : Fin 3→K) (p : bil a b d c P Y≠0) (x : bil a b d c X Y≠0) :
      bil a b d c (project a b d c P Y) X≠0 := by rw [id,not_ne_iff.mp t,mul_zero,zero_sub]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two p) x)
  by_cases x : bil a b d c X U≠0
  · exact ⟨U,pass U pu x⟩
  by_cases p : bil a b d c P V≠0
  · exact ⟨V,pass V p xv⟩
  have lin (Q : Fin 3→K) : bil a b d c Q (U+V)=bil a b d c Q U+bil a b d c Q V := by dsimp [bil]; ring
  exact ⟨U+V,pass _ (by simpa [lin,not_ne_iff.mp p] using pu) (by simpa [lin,not_ne_iff.mp x] using xv)⟩

#print axioms choose
end ThreeCubesResearch.CubicGapExceptionalConicBase
