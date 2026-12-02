module

public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Polynomial parametrizations of a fixed nonzero sum of three cubes have
Jacobian rank at most one, with any number of parameters. -/

namespace ThreeCubesResearch.PolynomialJacobian
open MvPolynomial
variable {σ : Type*}
local notation "R" => MvPolynomial σ ℚ

/-- A two-coordinate minor of a polynomial map. -/
public noncomputable def minor (i j : σ) (f g : R) : R :=
  pderiv i f * pderiv j g - pderiv j f * pderiv i g

private theorem deriv_bound (i : σ) (p : R) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  apply Finset.sup_le
  intro m hm
  have hc := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hs := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hc))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by simp)] at hs
  omega

private theorem minor_bound (i j : σ) (f g : R) :
    (minor i j f g).totalDegree ≤ (f.totalDegree-1)+(g.totalDegree-1) := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (deriv_bound _ _) (deriv_bound _ _))

private theorem tangent {n : ℚ} {f g h : R} (eqn : f^3+g^3+h^3=C n) (i : σ) :
    f^2*pderiv i f + g^2*pderiv i g + h^2*pderiv i h = 0 := by
  have he := congrArg (pderiv i : R → R) eqn
  simp only [map_add,pderiv_pow,pderiv_C] at he
  have hh : (3:R)*(f^2*pderiv i f + g^2*pderiv i g + h^2*pderiv i h)=0 := by
    convert he using 1
    norm_num
    ring
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

private theorem normal {n : ℚ} {f g h : R} (eqn : f^3+g^3+h^3=C n) (i j : σ) :
    C n*minor i j f g =
      h^2*(f*minor i j g h+g*minor i j h f+h*minor i j f g) := by
  have a := tangent eqn i
  have b := tangent eqn j
  rw [←eqn]
  unfold minor
  linear_combination (f*pderiv j g-g*pderiv j f)*a+(g*pderiv i f-f*pderiv i g)*b

private theorem vanishing_of_max {n : ℚ} (hn : n≠0) {f g h : R}
    (eqn : f^3+g^3+h^3=C n) (i j : σ)
    (hf : f.totalDegree≤h.totalDegree) (hg : g.totalDegree≤h.totalDegree) :
    f*minor i j g h+g*minor i j h f+h*minor i j f g=0 := by
  by_cases hz : h.totalDegree=0
  · have hfz : f.totalDegree=0 := by omega
    have hgz : g.totalDegree=0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C.mp hfz,totalDegree_eq_zero_iff_eq_C.mp hgz,
      totalDegree_eq_zero_iff_eq_C.mp hz]
    simp [minor]
  have hh : h ≠ 0 := fun e => hz (by simp [e])
  by_contra hD
  have he := normal eqn i j
  have hn' : (C n : R)≠0 := by simpa using hn
  have hminor : minor i j f g≠0 := by
    intro hm
    exact (mul_ne_zero (pow_ne_zero 2 hh) hD) (he.symm.trans (by rw [hm,mul_zero]))
  have he' := congrArg totalDegree he
  rw [totalDegree_mul_of_isDomain hn' hminor, totalDegree_C, zero_add,
    totalDegree_mul_of_isDomain (pow_ne_zero 2 hh) hD, pow_two,
    totalDegree_mul_of_isDomain hh hh] at he'
  have := minor_bound i j f g
  omega

/-- Every Jacobian minor vanishes for a polynomial family on a nonzero fiber. -/
public theorem minors_vanish {n : ℚ} (hn : n≠0) {f g h : R}
    (eqn : f^3+g^3+h^3=C n) (i j : σ) :
    minor i j f g=0 ∧ minor i j g h=0 ∧ minor i j h f=0 := by
  have eg : g^3+h^3+f^3=C n := by rw [← eqn]; ring
  have eh : h^3+f^3+g^3=C n := by rw [← eqn]; ring
  let D := f*minor i j g h+g*minor i j h f+h*minor i j f g
  have d : D=0 := by
    by_cases hf : f.totalDegree≤h.totalDegree
    · by_cases hg : g.totalDegree≤h.totalDegree
      · exact vanishing_of_max hn eqn i j hf hg
      · dsimp [D]
        linear_combination vanishing_of_max hn eh i j (by omega) (by omega)
    · by_cases hg : g.totalDegree≤f.totalDegree
      · dsimp [D]
        linear_combination vanishing_of_max hn eg i j hg (by omega)
      · dsimp [D]
        linear_combination vanishing_of_max hn eh i j (by omega) (by omega)
  have hn' : (C n : R)≠0 := by simpa using hn
  refine ⟨?_,?_,?_⟩
  all_goals
    apply (mul_eq_zero.mp ?_).resolve_left hn'
  · simpa [D] using (normal eqn i j).trans (show h^2*D=0 by rw [d,mul_zero])
  · have e := normal eg i j
    dsimp [D] at d
    linear_combination e+f^2*d
  · have e := normal eh i j
    dsimp [D] at d
    linear_combination e+g^2*d

end ThreeCubesResearch.PolynomialJacobian
