import Dec28SACoeffs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases

/-! After two pivot equations, the interpolation determinant splits into two small blocks. -/
namespace ThreeCubesResearch.SampleHeight

open Matrix CubicBalance.SkewAlgebra

def ten {K : Type*} [CommRing K] (x : K) :=
  32768*x^10-3014656*x^9-163840*x^8-12544000*x^7+23558144*x^6+
    5735168*x^5+1086848*x^4-370240*x^3+28472*x^2+252*x-9

def five {K : Type*} [CommRing K] (x : K) :=
  64*x^5-3872*x^4-12584*x^3-2836*x^2-457*x+2

def low {K : Type*} [CommRing K] (x : K) : Matrix (Fin 3) (Fin 3) K :=
  !![G₁ x-omega x*E₁ x,G₀ x-a x^3*E₀ x,I₀ x;
     G₂ x-omega x*E₂ x,G₁ x-a x^3*E₁ x,I₁ x;
     G₃ x-omega x*E₃ x,G₂ x-a x^3*E₂ x,I₂ x]

def high {K : Type*} [CommRing K] (x : K) : Matrix (Fin 4) (Fin 4) K :=
  !![G₀ x,E₀ x,I₀ x,0;
     G₁ x,E₁ x,I₁ x,I₀ x;
     G₂ x,E₂ x,I₂ x,I₁ x;
     G₃ x,E₃ x,0,I₂ x]

set_option maxHeartbeats 2500000 in
theorem low_det {K : Type*} [CommRing K] (x : K) :
    (low x).det=81*a x^5*u x^3*v x^2*ten x := by
  rw [det_fin_three]
  simp [low]
  unfold ten G₀ G₁ G₂ G₃ E₀ E₁ E₂ E₃ I₀ I₁ I₂ omega alpha a u v delta b
  ring

#print axioms low_det

end ThreeCubesResearch.SampleHeight
