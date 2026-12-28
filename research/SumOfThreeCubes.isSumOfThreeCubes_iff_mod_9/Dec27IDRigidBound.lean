import Mathlib

/-! An unbalanced two-cube multiplier has bounded degree once the
degree of its pair sum is fixed. The proof works with common factors. -/
namespace ThreeCubesResearch.ID.Multiplier
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

private theorem wronskian_nonzero {F H : K[X]} (hF : F≠0) (hH : H≠0)
    (h : H.natDegree < F.natDegree) : wronskian F H ≠ 0 := by
  intro e
  unfold wronskian at e
  have eq := congrArg leadingCoeff (sub_eq_zero.mp e)
  rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_derivative,
    leadingCoeff_derivative] at eq
  have ht : (H.natDegree:K)=F.natDegree := by
    apply mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hF)
      (leadingCoeff_ne_zero.mpr hH))
    linear_combination eq
  exact h.ne (by exact_mod_cast ht)

omit [CharZero K] in
private theorem product_divides (a b D R : K[X]) :
    D^2*R ∣ wronskian (a*D^3) (b*R^2) := by
  refine ⟨a*D*(derivative b*R+C (2:K)*b*derivative R)-
      (derivative a*D+C (3:K)*a*derivative D)*b*R,?_⟩
  simp only [wronskian,derivative_mul,derivative_pow]
  norm_num
  ring

theorem small {a b : K} {L R D : K[X]} (ha : a≠0) (hD : D≠0)
    (hl : L.natDegree<D.natDegree)
    (h : (C a*(1-X))*D^3+(C b*X*L)*R^2=C a-X*L^3) :
    L.natDegree+2*R.natDegree=3*D.natDegree ∧ D.natDegree≤7*L.natDegree+2 := by
  let F := (C a*(1-X))*D^3
  let G := (C b*X*L)*R^2
  let H := C a-X*L^3
  change F+G=H at h
  have hon : natDegree (1-(X:K[X]))=1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt (by simp),natDegree_X]
  have hox : (1-(X:K[X]))≠0 := by intro hx;rw [hx,natDegree_zero] at hon;contradiction
  have hax := mul_ne_zero (C_ne_zero.mpr ha) hox
  have hF : F≠0 := mul_ne_zero hax (pow_ne_zero _ hD)
  have dF : F.natDegree=1+3*D.natDegree := by
    unfold F
    rw [natDegree_mul hax (pow_ne_zero _ hD),natDegree_pow,natDegree_C_mul ha,hon]
  have hH : H≠0 := by
    intro hz
    apply ha
    simpa [H] using congrArg (eval 0) hz
  have dH : H.natDegree≤1+3*L.natDegree := by
    unfold H
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X,natDegree_pow]
  have hHF : H.natDegree<F.natDegree := by omega
  have dG : G.natDegree=F.natDegree := by
    rw [show G=H-F by linear_combination h,natDegree_sub_eq_right_of_natDegree_lt hHF]
  have hG : G≠0 := by intro hg;rw [hg,natDegree_zero] at dG;omega
  have h1 := left_ne_zero_of_mul hG
  have h2 := right_ne_zero_of_mul hG
  have h3 := left_ne_zero_of_mul h1
  have h4 := right_ne_zero_of_mul h1
  have hb := left_ne_zero_of_mul h3
  have hr : R≠0 := fun he => h2 (by rw [he];ring)
  have hw := wronskian_nonzero hF hH hHF
  have hd : D^2*R ∣ wronskian F H := by
    rw [←h,wronskian_add_right,wronskian_self_eq_zero,zero_add]
    exact product_divides _ _ _ _
  have hlow := natDegree_le_of_dvd hd hw
  rw [natDegree_mul (pow_ne_zero _ hD) hr,natDegree_pow] at hlow
  have hupp := natDegree_wronskian_lt_add hw
  unfold G at dG
  rw [natDegree_mul h1 h2,natDegree_pow,natDegree_mul h3 h4,natDegree_mul hb X_ne_zero,
    natDegree_X,natDegree_C] at dG
  omega

#print axioms small
end ThreeCubesResearch.ID.Multiplier
