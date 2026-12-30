import Dec30QCOrbitSim
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! The last row of a conjugating similitude and the two quadratic conditions. -/
namespace ThreeCubesResearch.QC

namespace Sim
open NormGrid FX.Unitary Matrix

variable {R : Type*} [CommRing R]

variable [StarRing R] [IsDomain R] {w z x n b B e δ : R} {T : Mat R}

theorem other_side (h : Tᴴ * FX.Unitary.J * T = δ • FX.Unitary.J)
    (hd : T.det ≠ 0) : T * FX.Unitary.J * Tᴴ = δ • FX.Unitary.J := by
  let J₀ : Mat R := FX.Unitary.J
  have hh : J₀ * J₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J₀,FX.Unitary.J,mul_apply,Fin.sum_univ_three]
  change Tᴴ*J₀*T=δ • J₀ at h
  have e : (T*J₀*Tᴴ*J₀)*T = δ • T := by
    calc
      _ = T*J₀*(Tᴴ*J₀*T) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h,Matrix.mul_smul,Matrix.mul_assoc,hh,Matrix.mul_one]
  have f := congrArg (fun a => a*adjugate T) e
  rw [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_adjugate,smul_comm δ] at f
  have g : T*J₀*Tᴴ*J₀=δ • (1 : Mat R) := cancel hd f
  change T*J₀*Tᴴ = δ • J₀
  rw [←Matrix.mul_one (T*J₀*Tᴴ),←hh,←Matrix.mul_assoc,g,Matrix.smul_mul,Matrix.one_mul]

def row (A : Mat R) : Vec R := ⟨A 2 1,A 2 0,A 2 2⟩

theorem two_entries (h : Tᴴ * FX.Unitary.J * T = δ • FX.Unitary.J)
    (hd : T.det ≠ 0) (he : T*X n=M w z x b B e*T) :
    (mul n (row T) (bar (row T))).t = 0 ∧
    (mul n (row T) (bar (row T))).s = δ*e := by
  have ht := other_side h hd
  have hs : T*X n*FX.Unitary.J*Tᴴ = δ • (M w z x b B e * FX.Unitary.J) := by
    rw [he,Matrix.mul_assoc,Matrix.mul_assoc,←Matrix.mul_assoc T,ht,Matrix.mul_smul]
  have f := congrArg (fun Y : Mat R => Y 2 2) ht
  have g := congrArg (fun Y : Mat R => Y 2 2) hs
  simp [FX.Unitary.J,M,X,mul_apply,Fin.sum_univ_three] at f g
  simp only [mul,row,bar]
  exact ⟨by linear_combination f, by linear_combination g⟩

#print axioms other_side
#print axioms two_entries

end Sim

end ThreeCubesResearch.QC
