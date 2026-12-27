import Dec27Hermitian
import Dec26GridScale

/-! The exact integer test on a ternary Hermitian equation.
The single divisibility includes the parity required for reconstruction. -/
namespace ThreeCubesResearch.NormGrid.Hermitian
open EisensteinResidual QuadraticAlgebra SumOfThreeCubes Factors

structure Test (k e S : ℤ) (V : Eis) : Prop where
  nz : S ≠ 0
  cubic : 2*V.im-V.re=e*(S^3-2*k)
  divides : 2*e*S^2 ∣ e*S^3+V.re

variable {e k S n d z : ℤ} {V q C : Eis} {D : Vec Eis}

theorem Test.decode (h : Test k e S V) (he : e ≠ 0) (hn : V.norm=e^2*k^2) :
    ∃ x : ℤ, x^3+(S-x)^3=k ∧ V.re=e*S^2*(2*x-S) := by
  obtain ⟨x,hx⟩ := h.divides
  have hv : V.re=e*S^2*(2*x-S) := by linear_combination hx
  refine ⟨x,?_,hv⟩
  rw [norm_formula] at hn
  have hs := h.nz
  apply mul_left_cancel₀ (show 4*e^2*S^3 ≠ 0 by positivity)
  linear_combination 4*hn - 3*(V.re+e*S^2*(2*x-S))*hv -
    (2*V.im-V.re+e*(S^3-2*k))*h.cubic

theorem encode (hs : S ≠ 0) (hc : S=C.re+C.im) (hk : k=C.re^3+C.im^3)
    (hv : V=(↑(e*S):Eis)*C^2) : Test k e S V := by
  refine ⟨hs,?_,C.re,?_⟩ <;>
    simp only [hv,hc,hk,sq,re_mul,im_mul,re_intCast,im_intCast,Int.cast_id] <;> ring

structure Row (n d z S : ℤ) (q : Eis) (D : Vec Eis) : Prop where
  nz : q ≠ 0
  quad : R n D=sc (q.norm^2) ⟨z^2,d*z,d^2⟩
  test : Test (n*d^3-z^3) (q.norm^4) S (phase n q D)

theorem phase_norm (h : R n D=sc (q.norm^2) ⟨z^2,d*z,d^2⟩) :
    (phase n q D).norm=(q.norm^4)^2*(n*d^3-z^3)^2 := by
  rw [phase,map_mul,map_pow,QuadraticAlgebra.norm_star,←norm_R,h,norm_sc]
  simp only [N]
  ring

theorem Row.sound (h : Row n d z S q D) :
    ∃ x y : ℤ, x+y=S ∧ x^3+y^3+z^3=n*d^3 := by
  obtain ⟨x,hx,_⟩ := h.test.decode
    (pow_ne_zero 4 (EisensteinResidual.norm_pos h.nz).ne') (phase_norm h.quad)
  exact ⟨x,S-x,by ring,by linear_combination hx⟩

#print axioms Row.sound
end ThreeCubesResearch.NormGrid.Hermitian
