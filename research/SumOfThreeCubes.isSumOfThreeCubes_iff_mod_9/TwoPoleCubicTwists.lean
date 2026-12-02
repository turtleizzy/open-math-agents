import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic

/-! A normalized two-pole parametrization either has some exponent prime
to three that fixes its target cube class, or contracts to a polynomial
identity for the linear three-cubes target. -/
noncomputable section
namespace ThreeCubesResearch.TwoPoleCubicTwists
open Polynomial

theorem recover_cube (a c : ℚ) (j : ℕ) (nz : a≠0) (cop : ¬3∣j) (eq : c^3=a^j) :
    ∃ b : ℚ, b^3=a := by
  let k := j/3
  have alt : j = 3*k+1 ∨ j=3*k+2 := by dsimp [k];omega
  have nz' : a^k≠0 := pow_ne_zero _ nz
  rcases alt with e|e
  · refine ⟨c/a^k,?_⟩
    rw [div_pow,div_eq_iff (pow_ne_zero _ nz'),eq,e,pow_add,pow_mul']
    ring
  · have two : (c/a^k)^3=a^2 := by
      rw [div_pow,div_eq_iff (pow_ne_zero _ nz'),eq,e,pow_add,pow_mul']
      ring
    have cn : c/a^k≠0 := fun h => by rw [h,zero_pow (by decide)] at two; exact (pow_ne_zero 2 nz) two.symm
    refine ⟨a/(c/a^k),?_⟩
    rw [div_pow,div_eq_iff (pow_ne_zero _ cn),two]
    ring

theorem unique_class (u v a b : ℚ) (j : ℕ) (ua : u≠0) (va : v≠0) (ba : b≠0)
    (cop : ¬3∣j) (same : a^3*v^j=b^3*u^j) :
    ∃ c : ℚ,c^3=u/v := by
  apply recover_cube (u/v) (a/b) j (div_ne_zero ua va) cop
  rw [div_pow,div_pow,div_eq_div_iff (pow_ne_zero _ ba) (pow_ne_zero _ va)]
  simpa only [mul_comm (u^j) (b^3)] using same

theorem from_support (P : ℚ[X]) (h : ∀ j, ¬3∣j → P.coeff j=0) :
    expand ℚ 3 (contract 3 P)=P := by
  ext j
  rw [coeff_expand (by decide : 0<3)]
  split_ifs with hd
  · rw [coeff_contract (by decide : 3≠0),Nat.div_mul_cancel hd]
  · exact (h j hd).symm

theorem stable_linear (n : ℚ) (nz : n≠0) (P : Fin 3 → ℚ[X])
    (cub : (P 0)^3+(P 1)^3+(P 2)^3=C n*X^3)
    (support : ∀ i j, ¬3∣j → (P i).coeff j=0) :
    ∃ A B D : ℚ[X], A^3+B^3+D^3=X := by
  let F (i : Fin 3) := contract 3 (P i)
  have restored (i) : expand ℚ 3 (F i)=P i := from_support _ (support i)
  have smaller : (F 0)^3+(F 1)^3+(F 2)^3=C n*X := by
    apply expand_injective (by decide : 0<3)
    simp only [map_add,map_pow,map_mul,expand_C,expand_X,restored]
    exact cub
  let v : ℚ[X] := C n⁻¹*X
  refine ⟨(F 0).comp v,(F 1).comp v,(F 2).comp v,?_⟩
  have h := congrArg (fun f : ℚ[X] => f.comp v) smaller
  simp only [add_comp,pow_comp,mul_comp,C_comp,X_comp] at h
  rw [h]
  simp [v,←mul_assoc,←C_mul,nz]

#print axioms recover_cube
#print axioms unique_class
#print axioms from_support
#print axioms stable_linear
end ThreeCubesResearch.TwoPoleCubicTwists
