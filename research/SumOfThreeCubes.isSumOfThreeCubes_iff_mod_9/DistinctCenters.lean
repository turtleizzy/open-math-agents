import NonflexCenters
import Mathlib.NumberTheory.FLT.Polynomial

/-! A nonconstant polynomial curve on the cubic surface with coprime
denominator and numerators cannot stay in a plane where two coordinates
agree up to sign. This permits choosing rational tangent centers away from
all six such planes while keeping their denominator congruences. -/

namespace ThreeCubesResearch.DistinctCenters

open CubicPath FlexAvoidance SecantCenters NonflexCenters Polynomial SumOfThreeCubes

theorem of_unit {n : ℤ} {P : Point ℤ} (h : On n P) (hd : IsUnit (P 3)) :
    IsSumOfThreeCubes n := by
  unfold On at h
  rcases Int.isUnit_iff.mp hd with e | e
  · exact ⟨P 0,P 1,P 2,by simpa [e] using h.symm⟩
  · refine ⟨-P 0,-P 1,-P 2,?_⟩
    rw [e] at h
    linear_combination h

private theorem nonconstant {n a b : ℤ} (hn : ¬IsSumOfThreeCubes n) (F : Point ℤ[X])
    (P Q : Point ℤ) (hF : ∀ t, On n (atParam F t)) (h0 : atParam F 0=scale a P)
    (h1 : atParam F 1=scale b Q) (ha : a≠0) (hb : b≠0) (hp : P 3≠0)
    (hc : IsCoprime (P 3) (Q 3))
    (geom : IsCoprime ((F 3).map (Int.castRingHom ℚ)) ((numeratorProduct F).map (Int.castRingHom ℚ))) :
    (F 3).natDegree≠0 := by
  intro hdeg
  obtain ⟨d,hd⟩ := natDegree_eq_zero.mp hdeg
  have e : (F 3).eval 0=a*P 3 := congrFun h0 3
  rw [← hd,eval_C] at e
  have hd0 : d≠0 := e ▸ mul_ne_zero ha hp
  obtain ⟨t,g,W,_,hs,_,on,_,cop⟩ :=
    of_endpoints_avoid hd0 1 one_ne_zero F P Q hF h0 h1 ha hb hp hc geom
  have h : (F 3).eval (t:ℤ)=(g:ℤ)*W 3 := congrFun hs 3
  rw [← hd,eval_C] at h
  have hcW := cop.of_mul_right_left.of_mul_right_left.of_mul_right_left
  exact hn (of_unit on (hcW.isRelPrime.isUnit_of_dvd ⟨g,by rw [h,mul_comm]⟩))

private theorem distinct_poly {n : ℚ} (hn : n≠0) {a b c d : ℚ[X]}
    (hd : d.natDegree≠0) (ha : IsCoprime d a) (hc : IsCoprime d c)
    (eqn : a^3+b^3+c^3=C n*d^3) : a^2≠b^2 := by
  have nu : ¬IsUnit d := fun h => hd (natDegree_eq_zero_of_isUnit h)
  have nz {e : ℚ[X]} (h : IsCoprime d e) : e≠0 := by
    rintro rfl
    exact nu (h.isRelPrime.isUnit_of_dvd (dvd_zero _))
  intro he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hes | hes
  · have eqn' : C (-n)*d^3+C (2:ℚ)*a^3+C (1:ℚ)*c^3=0 := by
      rw [← hes] at eqn
      simp only [map_neg,map_ofNat,map_one]
      linear_combination eqn
    have h := Polynomial.flt_catalan (p:=3) (q:=3) (r:=3) (by decide) (by decide) (by decide)
      (by decide) (by norm_num : (3:ℚ)≠0) (by norm_num) (by norm_num)
      (show d≠0 by rintro rfl; exact hd natDegree_zero) (nz ha) (nz hc) ha (neg_ne_zero.mpr hn)
      (by norm_num) one_ne_zero eqn'
    exact hd h.1
  · have h : d ∣ c^3 := by
      refine ⟨C n*d^2,?_⟩
      rw [hes] at eqn
      linear_combination eqn
    exact nu (hc.pow_right.isRelPrime.isUnit_of_dvd h)

noncomputable def exceptionalPolynomial (F : Point ℤ[X]) : ℤ[X] :=
  (F 0^2-F 1^2)*(F 0^2-F 2^2)*(F 1^2-F 2^2)

private theorem avoids_planes {n : ℤ} (hn : n≠0) (F : Point ℤ[X])
    (hF : ∀ t, On n (atParam F t)) (hd : (F 3).natDegree≠0)
    (geom : IsCoprime ((F 3).map (Int.castRingHom ℚ)) ((numeratorProduct F).map (Int.castRingHom ℚ))) :
    exceptionalPolynomial F≠0 := by
  let φ := Int.castRingHom ℚ
  let f (i : Fin 4) := (F i).map φ
  have eqZ : F 0^3+F 1^3+F 2^3=C n*F 3^3 := Polynomial.funext (fun t => by
    simpa only [On,atParam,eval_add,eval_mul,eval_pow,eval_C] using hF t)
  have eqn : f 0^3+f 1^3+f 2^3=C (n:ℚ)*f 3^3 := by
    simpa [f,φ] using congrArg (Polynomial.map φ) eqZ
  have hn' : (n:ℚ)≠0 := by exact_mod_cast hn
  have hd' : (f 3).natDegree≠0 := by
    rwa [show (f 3).natDegree=(F 3).natDegree from natDegree_map_eq_of_injective Int.cast_injective _]
  change IsCoprime (f 3) _ at geom
  simp only [numeratorProduct,Polynomial.map_mul] at geom
  have h0 : IsCoprime (f 3) (f 0) := geom.of_mul_right_left.of_mul_right_left
  have h1 : IsCoprime (f 3) (f 1) := geom.of_mul_right_left.of_mul_right_right
  have h2 : IsCoprime (f 3) (f 2) := geom.of_mul_right_right
  have a := distinct_poly hn' hd' h0 h2 eqn
  have b := distinct_poly (b:=f 2) hn' hd' h0 h1 (by linear_combination eqn)
  have c := distinct_poly (b:=f 2) hn' hd' h1 h0 (by linear_combination eqn)
  intro e
  have he := congrArg (Polynomial.map φ) e
  simp only [exceptionalPolynomial,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_zero] at he
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr a) (sub_ne_zero.mpr b)) (sub_ne_zero.mpr c) he

/-- A potential counterexample has rational points whose denominators avoid
any prescribed finite set and each numerator, and all three squared
numerators may be chosen distinct. -/
theorem exists_center {n m : ℤ} (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (hnI : ¬IsSumOfThreeCubes n) (hm : m≠0) :
    ∃ W : Point ℤ, On n W ∧ W 3≠0 ∧ IsCoprime (W 3) (m*W 0*W 1*W 2) ∧
      W 0^2≠W 1^2 ∧ W 0^2≠W 2^2 ∧ W 1^2≠W 2^2 := by
  obtain ⟨F,P,Q,a,b,ha,hb,hP,_,hc,hF,h0,h1,geom⟩ := coprime_curve n hn
  have hd := nonconstant hnI F P Q hF h0 h1 ha hb hP hc geom
  have hn0 : n≠0 := by rintro rfl; exact hnI ⟨0,0,0,by norm_num⟩
  obtain ⟨t,g,W,_,hw,ht,hon,hD,hcop⟩ :=
    of_endpoints_avoid hm _ (avoids_planes hn0 F hF hd geom) F P Q hF h0 h1 ha hb hP hc geom
  simp only [exceptionalPolynomial,eval_mul,eval_pow,eval_sub] at ht
  change ((atParam F t) 0^2-(atParam F t) 1^2)*((atParam F t) 0^2-(atParam F t) 2^2)*
    ((atParam F t) 1^2-(atParam F t) 2^2)≠0 at ht
  rw [hw] at ht
  simp only [scale,mul_pow] at ht
  refine ⟨W,hon,hD,hcop,?_,?_,?_⟩ <;> intro h <;> apply ht <;> simp [h]

end ThreeCubesResearch.DistinctCenters
