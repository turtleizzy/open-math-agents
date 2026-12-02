import PolynomialDenominatorGluing
import Mathlib.Data.Rat.Cast.CharZero

namespace ThreeCubesResearch.RationalPolynomialGluing
open Polynomial

private theorem clear_one (f : ℚ[X]) :
    ∃ h : ℕ, h≠0 ∧ ∃ P : ℤ[X], ∀ t : ℤ, ((P.eval t:ℤ):ℚ)=(h:ℚ)*f.eval (t:ℚ) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨h,nh,P,e⟩ := hf
    obtain ⟨k,nk,Q,j⟩ := hg
    refine ⟨h*k,mul_ne_zero nh nk,C (k:ℤ)*P+C (h:ℤ)*Q,?_⟩
    intro t
    simp only [eval_add,eval_mul,eval_C,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,e,j]
    ring
  | monomial n q =>
    refine ⟨q.den,q.den_ne_zero,monomial n q.num,?_⟩
    intro t
    have val := (div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den:ℚ)≠0)).mp q.num_div_den
    simp only [eval_monomial,Int.cast_mul,Int.cast_pow]
    linear_combination (t:ℚ)^n*val

theorem clear_vector {ι : Type*} [Fintype ι] (f : ι → ℚ[X]) :
    ∃ h : ℕ, h≠0 ∧ ∃ P : ι → ℤ[X], ∀ i (t : ℤ), (((P i).eval t:ℤ):ℚ)=(h:ℚ)*(f i).eval (t:ℚ) := by
  classical
  choose h nh P e using fun i => clear_one (f i)
  let H := ∏ i, h i
  have H0 : H≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => nh i)
  have div (i : ι) : h i∣H := Finset.dvd_prod_of_mem h (Finset.mem_univ i)
  choose k hk using div
  refine ⟨H,H0,fun i => C (k i:ℤ)*P i,?_⟩
  intro i t
  simp only [eval_mul,eval_C,Int.cast_mul,Int.cast_natCast,e,hk i,Nat.cast_mul]
  ring

/-- Strong approximation at two relatively prime moduli on an affine
polynomial family, allowing its coefficients to have any denominators. -/
theorem patch {ι : Type*} [Fintype ι] (f : ι → ℚ[X]) (A B : ℕ)
    (hA : A≠0) (hB : B≠0) (cop : A.Coprime B)
    (x y : ι → ℤ) (hx : ∀ i, (f i).eval 0=(x i:ℚ)) (hy : ∀ i, (f i).eval 1=(y i:ℚ)) :
    ∃ t : ℤ, ∃ w : ι → ℤ, ∀ i, (f i).eval (t:ℚ)=(w i:ℚ) ∧
      w i≡x i [ZMOD (A:ℤ)] ∧ w i≡y i [ZMOD (B:ℤ)] := by
  obtain ⟨H,nh,P,ep⟩ := clear_vector f
  have e₀ (i : ι) : (P i).eval 0=(H:ℤ)*x i := by
    have e := ep i 0
    simp only [Int.cast_zero,hx] at e
    exact_mod_cast e
  have e₁ (i : ι) : (P i).eval 1=(H:ℤ)*y i := by
    have e := ep i 1
    simp only [Int.cast_one,hy] at e
    exact_mod_cast e
  obtain ⟨t,w,hw⟩ := PolynomialDenominatorGluing.endpoint_patch P H A B nh hA hB cop x y e₀ e₁
  refine ⟨t,w,fun i => ⟨?_,(hw i).2⟩⟩
  have h := ep i t
  rw [(hw i).1,Int.cast_mul,Int.cast_natCast] at h
  exact mul_left_cancel₀ (by exact_mod_cast nh : (H:ℚ)≠0) h.symm

#print axioms clear_vector
#print axioms patch
end ThreeCubesResearch.RationalPolynomialGluing
