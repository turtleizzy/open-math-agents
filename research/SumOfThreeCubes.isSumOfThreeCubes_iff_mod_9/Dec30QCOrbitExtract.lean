import Dec30QCOrbitCubic
import Dec29FXUnitaryEis
import Dec26GridLift

/-! The isotropic vector records an ordered triple and its exact scale. -/
namespace ThreeCubesResearch.QC

namespace Sim
open NormGrid FX.Unitary Matrix EisensteinResidual

theorem first {R : Type*} [CommRing R] [StarRing R] [IsDomain R]
    {w z x n b B e δ : R} {T : Mat R} (h : Tᴴ * FX.Unitary.J * T = δ • FX.Unitary.J)
    (hd : T.det ≠ 0) (he : T*X n=M w z x b B e*T) (hw : w+z+1=0) :
    (mul n (row T) (bar (row T))).r = -(δ*e)*x := by
  have ht := other_side h hd
  let L := M w z x b B e
  have hv : T*X n*X n=L*L*T := by
    unfold L
    rw [he,Matrix.mul_assoc,he,Matrix.mul_assoc]
  have hs : T*X n*X n*FX.Unitary.J*Tᴴ = δ • (L*L*FX.Unitary.J) := by
    rw [hv,Matrix.mul_assoc,Matrix.mul_assoc,←Matrix.mul_assoc T,ht,Matrix.mul_smul]
  have g := congrArg (fun Y : Mat R => Y 2 2) hs
  simp [FX.Unitary.J,L,M,X,mul_apply,Fin.sum_univ_three] at g
  simp only [mul,row,bar]
  linear_combination g + δ*e*x * hw

def f (n : ℤ) (u : Vec Eis) := (NormGrid.R n u).r
def d (n : ℤ) (u : Vec Eis) := (NormGrid.R n u).s
def h (n : ℤ) (u : Vec Eis) := (NormGrid.R n u).t

theorem extract {n x y z : ℤ} {T : Mat Eis} {q : Eis}
    (hq : q ≠ 0) (he : T * X (n:Eis) = target x y z * T)
    (hg : Tᴴ * FX.Unitary.J * T = (q*star q) • FX.Unitary.J)
    (hd : T.det = q*star q*q) :
    h n (row T) = 0 ∧ d n (row T) = q.norm*(y+z) ∧
    f n (row T) = -d n (row T)*x ∧
    out n q (row T) = (d n (row T):Eis)^2 * beta y z := by
  have ht : T.det ≠ 0 := by rw [hd]; exact mul_ne_zero (mul_ne_zero hq (star_ne_zero.mpr hq)) hq
  unfold target at he
  have e := R_cast n (row T)
  change liftE (NormGrid.R n (row T)) = mul (n:Eis) (row T) (bar (row T)) at e
  obtain ⟨h₁,h₂⟩ := two_entries hg ht he
  have h₀ := first hg ht he Wtrace
  rw [←e] at h₀ h₁ h₂
  have h' : h n (row T)=0 := by
    apply Int.cast_injective (α:=Eis)
    rw [Int.cast_zero]
    exact h₁
  have d' : d n (row T) = q.norm * (y+z) := by
    apply Int.cast_injective (α:=Eis)
    rw [Int.cast_mul,Int.cast_add,norm_eis]
    exact h₂
  refine ⟨h',d',?_,?_⟩
  · rw [d']
    apply Int.cast_injective (α:=Eis)
    push_cast
    rw [norm_eis]
    exact h₀
  · rw [out,cubic he,hd,d']
    push_cast
    rw [norm_eis]
    ring

#print axioms first
#print axioms extract

end Sim

end ThreeCubesResearch.QC
