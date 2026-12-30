import Dec30QCFlagKey
import Dec29FXUnitaryEis

/-! The third column of an integral similitude and its ordered minor. -/
namespace ThreeCubesResearch.QC

namespace Flag
open EisensteinResidual QuadraticAlgebra

open Matrix FX.Unitary

variable {R : Type*} [CommRing R] [StarRing R] [IsDomain R] {q : R} {T : Mat R}

theorem minor (hq : q ≠ 0)
    (hg : Tᴴ * FX.Unitary.J * T = (q*star q) • FX.Unitary.J)
    (hd : T.det = q*star q*q) :
    T 2 2*T 0 0-T 0 2*T 2 0=q*star (T 2 2) := by
  have h (j : Fin 3) := congrArg (fun Y : Mat R => Y 2 j) hg
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  simp [FX.Unitary.J,mul_apply,Fin.sum_univ_three] at h₀ h₁ h₂
  rw [det_fin_three] at hd
  apply mul_left_cancel₀ (mul_ne_zero hq (star_ne_zero.mpr hq))
  linear_combination (T 0 1*T 2 2-T 2 1*T 0 2)*h₀ -
    (T 2 2*T 0 0-T 0 2*T 2 0)*h₁ +
    (T 2 1*T 0 0-T 0 1*T 2 0)*h₂ + star (T 2 2)*hd

structure Column (q a b c : Eis) (x y z : ℤ) : Prop where
  iso : star a*a + star c*b + star b*c = 0
  orth : star a*((x:Eis)*a+star (beta y z)*c) +
    star c*(beta y z*a+W*x*b) + star b*((y+z:Eis)*b+star W*x*c) = 0
  wedge : star (beta y z)*c^2+(1-star W)*x*a*c-(y+z:Eis)*a*b=q*star c

theorem column {q : Eis} {T : Mat Eis} {n x y z : ℤ} (hq : q ≠ 0)
    (he : T * X (n:Eis) = target x y z * T)
    (hg : Tᴴ * FX.Unitary.J * T = (q*star q) • FX.Unitary.J)
    (hd : T.det = q*star q*q) :
    Column q (T 0 2) (T 1 2) (T 2 2) x y z := by
  have h (j : Fin 3) := congrArg (fun Y : Mat Eis => Y 2 j) hg
  have h₀ := h 0
  have h₂ := h 2
  simp [FX.Unitary.J,mul_apply,Fin.sum_univ_three] at h₀ h₂
  have f := minor hq hg hd
  have u (i : Fin 3) := congrArg (fun Y : Mat Eis => Y i 2) he
  have u₀ := u 0
  have u₁ := u 1
  have u₂ := u 2
  simp [target,M,X,mul_apply,Fin.sum_univ_three] at u₀ u₁ u₂
  rw [u₀,u₁,u₂] at h₀
  rw [u₀,u₂] at f
  exact ⟨by linear_combination h₂,by linear_combination h₀,by linear_combination f⟩

#print axioms minor
#print axioms column

end Flag

end ThreeCubesResearch.QC
