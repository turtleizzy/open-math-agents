import Dec27QuadCubic

/-! Specialize the character estimate to a quadratic in the cube of the
parameter. The leading or constant coefficient is allowed to vanish. -/
namespace ThreeCubesResearch.CubicStep.Quad
open Polynomial
noncomputable section

variable {K : Type*} [Field K] {a b c : K}

private theorem quadratic [IsAlgClosed K] (h2 : (2:K)≠0)
    (hd : b^2-4*a*c≠0) (hc : a≠0 ∨ c≠0) :
    ∃ t : K, t≠0 ∧ a*t^2+b*t+c=0 ∧ 2*a*t+b≠0 := by
  by_cases ha : a=0
  · subst a
    have nb : b≠0 := by intro e;apply hd;rw [e];ring
    exact ⟨-c/b,div_ne_zero (neg_ne_zero.mpr (hc.resolve_left (fun h => h rfl))) nb,
      by field_simp;ring,by simpa using nb⟩
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-4*a*c) (by decide : 0<2)
  have ns : s≠0 := by intro e;apply hd;rw [←hs,e];ring
  obtain ⟨r,hr,nr,rb⟩ : ∃ r, r^2=b^2-4*a*c ∧ r≠0 ∧ r≠b := by
    by_cases e : s=b
    · refine ⟨-s,by rw [neg_sq,hs],neg_ne_zero.mpr ns,?_⟩
      intro f
      apply mul_ne_zero h2 ns
      linear_combination e-f
    exact ⟨s,hs,ns,e⟩
  let t := (r-b)/(2*a)
  have et : 2*a*t=r-b := mul_div_cancel₀ _ (mul_ne_zero h2 ha)
  refine ⟨t,div_ne_zero (sub_ne_zero.mpr rb) (mul_ne_zero h2 ha),?_,?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 h2) ha)
    linear_combination hr + (2*a*t+b+r)*et
  rw [et,sub_add_cancel]
  exact nr

def sext (a b c : K) : K[X] := C a*X^6+C b*X^3+C c

theorem sext_deg (a b c : K) : (sext a b c).natDegree ≤ 6 := by
  unfold sext
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  simp

theorem sext_eval (a b c t : K) : (sext a b c).eval t=a*t^6+b*t^3+c := by
  simp [sext]

theorem one_of_simple {P : K[X]} {x : K} (h : P.eval x=0) (h' : P.derivative.eval x≠0) :
    rootMultiplicity x P=1 := by
  have he : P.derivative≠0 := by intro e;apply h';rw [e,eval_zero]
  have hp : P≠0 := by intro e;apply he;rw [e,map_zero]
  have u := (rootMultiplicity_pos hp).mpr (show P.IsRoot x from h)
  have v := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero P x he
  rw [rootMultiplicity_eq_zero (show ¬P.derivative.IsRoot x from h')] at v
  omega

theorem sext_one [IsAlgClosed K] (h2 : (2:K)≠0) (h3 : (3:K)≠0)
    (hd : b^2-4*a*c≠0) (hc : a≠0 ∨ c≠0) :
    ∃ x, rootMultiplicity x (sext a b c)=1 := by
  obtain ⟨t,nt,et,ht⟩ := quadratic h2 hd hc
  obtain ⟨x,ex⟩ := IsAlgClosed.exists_pow_nat_eq t (by decide : 0<3)
  have nx : x≠0 := by intro h;apply nt;rw [←ex,h];ring
  refine ⟨x,one_of_simple ?_ ?_⟩
  · rw [sext_eval,show x^6=(x^3)^2 by ring,ex,et]
  rw [show (sext a b c).derivative.eval x=3*x^2*(2*a*x^3+b) by
    simp [sext,derivative_mul,derivative_pow];ring,ex]
  exact mul_ne_zero (mul_ne_zero h3 (pow_ne_zero _ nx)) ht

#print axioms sext_one
end
end ThreeCubesResearch.CubicStep.Quad
