import Dec30QCJetProject

/-! Cubes and polynomial coprimality survive the projection at precision nine. -/
namespace ThreeCubesResearch.QC

namespace Jet

open Polynomial

def CubeKernel (R : Type*) [CommRing R] : Prop := ∃ u : R, u^3=0 ∧ ∀ a : R, 3*a=0 → u ∣ a

variable {R : Type*} [CommRing R] {A B U V : R[X]}

theorem kernel_poly (hf : CubeKernel R) (h : 3*A=0) : A^3=0 := by
  obtain ⟨u,hu,hc⟩ := hf
  have hd : C u ∣ A := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply hc
    have he := congrArg (fun f : R[X] => f.coeff i) h
    simpa only [coeff_ofNat_mul,coeff_zero] using he
  obtain ⟨D,rfl⟩ := hd
  rw [mul_pow,← map_pow,hu,map_zero,zero_mul]

theorem cube_transfer (hf : CubeKernel R) (h : 3*U=3*A) : U^3=A^3 := by
  have he := kernel_poly hf (show 3*(U-A)=0 by linear_combination h)
  linear_combination he+U*A*h

theorem close_coprime (hf : CubeKernel R) (h : IsCoprime A B)
    (hu : 3*U=3*A) (hv : 3*V=3*B) : IsCoprime U V := by
  obtain ⟨x,y,hxy⟩ := h
  have he : 3*(x*U+y*V-1)=0 := by linear_combination x*hu+y*hv+3*hxy
  have hD := kernel_poly hf he
  let f := x*U+y*V-1
  refine ⟨x*(1-f+f^2),y*(1-f+f^2),?_⟩
  unfold f
  linear_combination hD

variable [CharP R 9]

theorem contract_coprime (hf : CubeKernel R) (h : IsCoprime A B)
    (ha : 3*derivative A=0) (hb : 3*derivative B=0) :
    IsCoprime (contract 3 A) (contract 3 B) :=
  (isCoprime_expand (by decide : 3 ≠ 0)).mp
    (close_coprime hf h (project ha) (project hb))

#print axioms kernel_poly
#print axioms cube_transfer
#print axioms close_coprime
#print axioms contract_coprime

end Jet

end ThreeCubesResearch.QC
