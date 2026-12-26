import Dec26Image63NineThree
import Dec26RamifiedSymbol

/-! Determine the orientation of a cubic Jacobi sum at 9p. If the split
prime is inactive, its residue must be one modulo nine. -/
namespace ThreeCubesResearch.PrimeImage
open InertResidualFactors EisensteinCube DyadicNorm
open EisensteinResidual QuadraticAlgebra CubicJacobi RamifiedSymbol

variable {C A B : Eis} {p : ℕ} [hp : Fact p.Prime]
variable {u w : ℤ} {χ : MulChar (ZMod p) Eis}

theorem ramified_cube (co : IsCoprime (B^3) (star (B^3))) (hn : ¬3∣(B^3).norm) :
    Ramified (B^3) 1 := by
  have hi : 3∣(B^3).im := dvd_trans (by decide : (3:ℤ)∣6) (im_cube B)
  have hw : (B^3).norm=B.norm^3 := map_pow _ _ _
  have hh := im_eighteen co hn hi hw
  refine ⟨one_pow _,?_⟩
  rw [Int.modEq_iff_dvd]
  simp
  omega

theorem ramified_image (sp : p%3=1) (ho : orderOf χ=3)
    (co : IsCoprime C (star C)) (hn : ¬3∣C.norm)
    (e : C=jacobiSum χ χ*B^3) : Ramified C (χ 3) := by
  have dv : B^3∣C := ⟨_,by rw [e,mul_comm]⟩
  have cb := (co.of_isCoprime_of_dvd_left dv).of_isCoprime_of_dvd_right
    (show star (B^3)∣star C by rw [e,star_mul];exact dvd_mul_right _ _)
  have nb : ¬3∣(B^3).norm := fun d => hn (by rw [e,map_mul];exact dvd_mul_of_dvd_right d _)
  simpa only [e,mul_one] using RamifiedSymbol.mul (jacobi sp ho) (ramified_cube cb nb)

theorem norm_ramified (h : Ramified C A) :
    C.norm ≡ (C.re-C.im)^2*(1+3*A.im) [ZMOD 9] := by
  obtain ⟨i,hi⟩ := RamifiedSymbol.primary h
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h.2
  refine Int.modEq_iff_dvd.mpr ⟨k*C.re-i*(2*C.re-C.im)*A.im,?_⟩
  rw [norm_formula]
  linear_combination C.re*hk-3*(2*C.re-C.im)*A.im*hi

private theorem residue {x y : ℤ} (h : x ≡ y [ZMOD 9]) : x%9=y%9 := h

private theorem cubic_sign {w : ℤ} (hn : ¬3∣w) : w^3%9=1 ∨ w^3%9=8 := by
  have := cubic w
  omega

omit hp in
theorem inactive_one (sp : p%3=1) (hn : ¬3∣C.norm) (h : Ramified C 1)
    (hnm : C.norm=w^3) (hu : C.re-C.im=(p:ℤ)*u^3) (nu : ¬3∣u) : p%9=1 := by
  have hw : ¬3∣w := fun d => hn (by rw [hnm];exact dvd_pow d (by decide))
  have hh := residue (norm_ramified h)
  rw [hnm,hu,show (1:Eis).im=0 by rfl,mul_zero,add_zero,mul_one,
    sq,Int.mul_emod,Int.mul_emod (p:ℤ)] at hh
  have sw := cubic_sign hw
  have sp' : (p:ℤ)%9=1 ∨ (p:ℤ)%9=4 ∨ (p:ℤ)%9=7 := by omega
  rcases cubic_sign nu with a|a <;> rcases sp' with b|b|b <;>
    rw [a,b] at hh <;> norm_num at hh <;> omega

omit hp in
theorem active_value (sp : p%3=1) (hn : ¬3∣C.norm) (h : Ramified C A)
    (hnm : C.norm=(p:ℤ)*w^3) (hu : C.re-C.im=u^3) (nu : ¬3∣u) :
    A=root^((p-1)/3) := by
  have hw : ¬3∣w := fun d => hn (by rw [hnm];exact dvd_mul_of_dvd_right (dvd_pow d (by decide)) _)
  have hh := residue (norm_ramified h)
  rw [hnm,hu,sq,Int.mul_emod,Int.mul_emod (u^3*u^3),Int.mul_emod (u^3)] at hh
  have k : (p:ℤ)%9=1 ∨ (p:ℤ)%9=4 ∨ (p:ℤ)%9=7 := by omega
  have hi : (p:ℤ)%9=(1+3*A.im)%9 := by
    have e : (1+3*A.im)%9=1 ∨ (1+3*A.im)%9=4 ∨ (1+3*A.im)%9=7 := by omega
    rcases cubic_sign nu with a|a <;> rcases cubic_sign hw with b|b <;>
      rw [a,b] at hh <;> norm_num at hh <;> omega
  obtain ⟨i,hi',rfl⟩ := primitive_root.eq_pow_of_pow_eq_one h.1
  rw [←pow_mod_orderOf root ((p-1)/3),←primitive_root.eq_orderOf]
  have ie : i=((p-1)/3)%3 := by
    interval_cases i
    · rw [show (root^0).im=0 by decide +kernel] at hi;omega
    · rw [show (root^1).im=1 by decide +kernel] at hi;omega
    · rw [show (root^2).im= -1 by decide +kernel] at hi;omega
  rw [ie]

end ThreeCubesResearch.PrimeImage
