import ReducedSectionCertificate

/-! Homogenization preserves the cubic identity including its exact powers
of the two parameter coordinates. -/
namespace ThreeCubesResearch.SectionHomogeneousLevel
open Polynomial SectionProjectiveCharts

private theorem cube (p : ℤ[X]) (d : ℕ) (hp : p.natDegree≤d) :
    (p^3).homogenize (d*3)=(p.homogenize d)^3 := by
  apply homogenize_eq_of_isHomogeneous ((p.isHomogeneous_homogenize).pow 3)
  simp [hp]

theorem level (A : Fin 3 → ℤ[X]) (D : ℤ[X]) (k : ℕ) (da : ∀ i,(A i).natDegree≤k+1)
    (dd : D.natDegree≤k) (eq : ∑ i,(A i)^3=X*D^3) (a b : ℤ) :
    ∑ i,(value (A i) (k+1) a b)^3=a*b^2*(value D k a b)^3 := by
  have h := congrArg (fun P : ℤ[X] => P.homogenize ((k+1)*3)) eq
  simp only [homogenize_finsetSum] at h
  simp_rw [fun i => cube (A i) (k+1) (da i)] at h
  have top : (D^3).natDegree≤k*3 := by rw [natDegree_pow]; nlinarith
  rw [show (k+1)*3=3+k*3 by omega,homogenize_mul X (D^3) (by simp) top,
    cube D k dd,homogenize_X (by decide : (3:ℕ)≠0)] at h
  have e := congrArg (MvPolynomial.eval ![a,b]) h
  simpa [value] using e

theorem rat_value (p : ℤ[X]) (d : ℕ) (dd : p.natDegree≤d) (a b : ℤ) (nz : b≠0) :
    ((value p d a b:ℤ):ℚ)=(p.map (Int.castRingHom ℚ)).eval ((a:ℚ)/(b:ℚ))*(b:ℚ)^d := by
  let f := Int.castRingHom ℚ
  change f (MvPolynomial.eval ![a,b] (p.homogenize d))=_
  have nb : (f ∘ ![a,b]) 1≠0 := by change (b:ℚ)≠0; exact_mod_cast nz
  rw [MvPolynomial.map_eval,←homogenize_map,
    eval_homogenize (natDegree_map_le.trans dd) _ nb]
  rfl

#print axioms level
#print axioms rat_value
end ThreeCubesResearch.SectionHomogeneousLevel
