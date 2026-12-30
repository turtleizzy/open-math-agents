import Dec29FXWildEuler

/-! Resonance divisibilities for the two normalized equations modulo 3. -/
namespace ThreeCubesResearch.FX.WildEuler
open Polynomial
variable {R : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R] [CharP R 3]
variable {L J i : ℕ} {V H G T B W D U : R[X]}

theorem low (jl : L < J) (nv : constantCoeff V ≠ 0)
    (uv : ¬IsUnit (constantCoeff V))
    (ch : constantCoeff T = constantCoeff H)
    (e : V^2 = H^3+X^J*G^3+X^(J+L)*T) :
    3 ∣ L ∨ 3 ∣ J+L := by
  have v0 : constantCoeff V ^ 2 = constantCoeff H ^ 3 := by
    have m := congrArg constantCoeff e
    simpa only [map_add,map_mul,const_X_pos (by omega : 0 < J),
      const_X_pos (by omega : 0 < J+L),map_pow,zero_mul,add_zero] using m
  have nv' : constantCoeff (2*V) ≠ 0 := by
    rw [map_mul,map_ofNat,two]
    exact mul_ne_zero (neg_ne_zero.mpr one_ne_zero) nv
  let A := ((J+L:ℕ):R[X])*T+E T
  have ee : (2*V)*E V = X^J*((J:R[X])*G^3+X^L*A) := by
    have d := congrArg E e
    simp only [E_sq,E_add,E_mul,E_pow,E_cube,mul_zero,add_zero,pow_add] at d
    unfold A
    rw [Nat.cast_add]
    linear_combination d
  obtain ⟨w,hw,fw⟩ := peel nv' ee
  have eq : (2*V)*E w = X^L*((L:R[X])*A+E A-2*X^(J-L)*w^2) := by
    have d := congrArg E fw
    simp only [E_mul,E_two,E_add,E_num,E_cube,E_pow,hw,zero_mul,zero_add,mul_zero,add_zero] at d
    have z : (X:R[X])^J = X^(J-L)*X^L := (pow_sub_mul_pow X jl.le).symm
    rw [z] at d
    linear_combination d
  have dv := extract nv' eq
  have a0 : constantCoeff A = ((J+L:ℕ):R)*constantCoeff H := by
    unfold A
    rw [map_add,map_mul,map_natCast,ch,E_const,add_zero]
  simp only [map_sub,map_add,map_mul,map_neg,map_one,map_natCast,a0,E_const,
    const_X_pos (by omega : 0 < J-L),mul_zero,zero_mul,add_zero,sub_zero,two] at dv
  by_contra! h
  obtain ⟨hl,hj⟩ := h
  rw [neg_one_mul,neg_dvd] at dv
  have div : constantCoeff V ∣ constantCoeff H := by
    rw [(cast_unit hl).dvd_mul_left,(cast_unit hj).dvd_mul_left] at dv
    exact dv
  obtain ⟨z,hz⟩ := div
  apply uv
  apply isUnit_of_dvd_one
  refine ⟨z^3,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 nv)
  rw [hz] at v0
  linear_combination v0

theorem high {P : R[X]} {ν : R} (nP : constantCoeff P = 0) (eP : E P = 0)
    (nb : constantCoeff B ≠ 0) (ub : ¬IsUnit (constantCoeff B))
    (ud : IsUnit (constantCoeff D))
    (u : U = 1+P*W)
    (ct : constantCoeff T = constantCoeff B^2 * constantCoeff D)
    (e : C ν*U = U^2*D^3 + X^L*T + (2*W+P*W^2)*B^3) :
    3 ∣ L := by
  let F := C ν * P - 2*U*P*D^3 - (2+2*P*W)*B^3
  have f0 : constantCoeff F = constantCoeff B^3 := by
    unfold F
    simp only [map_sub,map_mul,map_add,map_pow,nP,mul_zero,zero_mul,add_zero,
      two,map_neg,map_one]
    ring
  have eu : E U = P*E W := by
    rw [u,E_add,E_one,E_mul,eP,zero_mul,zero_add,zero_add]
  have eq : F*E W = X^L*((L:R[X])*T+E T) := by
    have d := congrArg E e
    simp only [E_add,E_mul,E_sq,E_cube,E_pow,E_C,E_two,eP,eu,zero_mul,mul_zero,zero_add,
      add_zero] at d
    unfold F
    linear_combination d
  have dv := extract (f0.symm ▸ pow_ne_zero 3 nb) eq
  rw [f0,map_add,map_mul,map_natCast,E_const,add_zero,ct] at dv
  by_contra h
  rw [(cast_unit h).dvd_mul_left,ud.dvd_mul_right,pow_succ (constantCoeff B) 2] at dv
  exact ub (isUnit_of_dvd_one ((mul_dvd_mul_iff_left (pow_ne_zero 2 nb)).mp
    (by rw [mul_one];exact dv)))

#print axioms low
#print axioms high
end ThreeCubesResearch.FX.WildEuler
