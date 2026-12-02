import PolynomialDenominatorSpectrum
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Finite exact search for an integral specialization at any rational
parameter of a given nonconstant polynomial map. -/
namespace ThreeCubesResearch.PolynomialCurveIntegralTest
open Polynomial IsFractionRing

theorem parameter_denominator (P : ℤ[X]) (hp : 0<P.degree) {t : ℚ} {v : ℤ}
    (ev : aeval t P=(v:ℚ)) : ∃ u : ℤ, (P.leadingCoeff:ℚ)*t=(u:ℚ) := by
  have root : aeval t (P-C v)=0 := by simp [ev]
  have d := den_dvd_of_is_root root
  rw [leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt hp)] at d
  obtain ⟨k,hk⟩ := d
  have e := (num_mul_den_eq_num_iff_eq' (A:=ℤ) (x:=t) (y:=t)).mpr rfl
  refine ⟨k*num ℤ t,?_⟩
  rw [hk]
  push_cast
  change t*((den ℤ t:ℤ):ℚ)=(num ℤ t:ℚ) at e
  linear_combination (k:ℚ)*e

def Fits (A : Fin 3 → ℤ[X]) (H : ℕ) (t : ℚ) : Prop :=
  ∀ i, ∃ x : ℤ, aeval t (A i)=(H:ℚ)*(x:ℚ)

/-- If a rational specialization exists, one is present in a single
finite residue interval, with denominator the fixed leading coefficient. -/
theorem finite_test (A : Fin 3 → ℤ[X]) (j : Fin 3) (pos : 0<(A j).degree)
    (H : ℕ) (hH : 0<H) :
    ∃ M : ℕ, 0<M ∧ ((∃ t : ℚ, Fits A H t) ↔
      ∃ r : Fin M, Fits A H ((r.val:ℚ)/((A j).leadingCoeff:ℚ))) := by
  let c := (A j).leadingCoeff
  have nc : c≠0 := leadingCoeff_ne_zero.mpr (fun h => by simp [h] at pos)
  have nq : (c:ℚ)≠0 := by exact_mod_cast nc
  let F (i : Fin 3) := ((A i).map (Int.castRingHom ℚ)).comp (C (c:ℚ)⁻¹*X)
  obtain ⟨K,nK,P,ep⟩ := RationalPolynomialGluing.clear_vector F
  let M := K*H
  have hM : 0<M := Nat.mul_pos (Nat.pos_of_ne_zero nK) hH
  have e (i : Fin 3) (u : ℤ) :
      (((P i).eval u:ℤ):ℚ)=(K:ℚ)*aeval ((u:ℚ)/(c:ℚ)) (A i) := by
    rw [ep]
    simp only [F,eval_comp,eval_mul,eval_C,eval_X,div_eq_mul_inv,aeval_def,eval₂_eq_eval_map]
    rw [mul_comm (c:ℚ)⁻¹ (u:ℚ)]
    rfl
  have test (u : ℤ) : Fits A H ((u:ℚ)/(c:ℚ)) ↔ ∀ i,(M:ℤ)∣(P i).eval u := by
    constructor
    · intro h i
      obtain ⟨x,hx⟩ := h i
      refine ⟨x,?_⟩
      apply (Int.cast_injective (α:=ℚ))
      push_cast
      rw [e,hx]
      dsimp [M]; push_cast; ring
    · intro h i
      obtain ⟨x,hx⟩ := h i
      refine ⟨x,?_⟩
      apply mul_left_cancel₀ (by exact_mod_cast nK : (K:ℚ)≠0)
      rw [←e,hx]
      dsimp [M]; push_cast; ring
  refine ⟨M,hM,?_,fun ⟨r,h⟩ => ⟨_,h⟩⟩
  rintro ⟨t,fit⟩
  obtain ⟨z,hz⟩ := fit j
  obtain ⟨u,hu⟩ := parameter_denominator (A j) pos (v:=(H:ℤ)*z) (by push_cast; exact hz)
  have ut : (u:ℚ)/(c:ℚ)=t := by rw [←hu]; field_simp; exact mul_comm _ _
  have hit := (test u).mp (ut ▸ fit)
  let r := u%(M:ℤ)
  have nm : 0<(M:ℤ) := by exact_mod_cast hM
  have hr : 0≤r := Int.emod_nonneg _ nm.ne'
  have lr : r<(M:ℤ) := Int.emod_lt_of_pos _ nm
  refine ⟨⟨r.toNat,by omega⟩,?_⟩
  have ec : (r.toNat:ℚ)=(r:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hr
  change Fits A H ((r.toNat:ℚ)/(c:ℚ))
  rw [ec,test]
  intro i
  have dv : (M:ℤ)∣u-r := ⟨u/(M:ℤ),by dsimp [r]; have := Int.emod_add_mul_ediv u (M:ℤ); omega⟩
  have di := dv.trans (sub_dvd_eval_sub u r (P i))
  exact (dvd_sub_right (hit i)).mp di

#print axioms parameter_denominator
#print axioms finite_test
end ThreeCubesResearch.PolynomialCurveIntegralTest
