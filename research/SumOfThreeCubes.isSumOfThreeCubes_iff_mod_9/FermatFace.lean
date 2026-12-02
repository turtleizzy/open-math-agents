import Mathlib.NumberTheory.FLT.Polynomial
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! Coefficient directions on the boundary Fermat cubic and a residue obstruction
to a nonconstant denominator on an exceptional 2-adic Newton face. -/
namespace ThreeCubesResearch.FermatFace

open Polynomial

private theorem two_terms {k : Type*} [Field k] {a b : k[X]} (e : a^3+b^3=0) :
    ∃ h : k[X], ∃ u v : k, a=C u*h ∧ b=C v*h := by
  by_cases ha : a=0
  · have hb : b=0 := by simpa [ha] using e
    exact ⟨0,0,0,by simp [ha],by simp [hb]⟩
  have eq : a^3=(-b)^3 := by linear_combination e
  have ab : a ∣ -b := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp (dvd_of_eq eq)
  have ba : -b ∣ a := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp (dvd_of_eq eq.symm)
  obtain ⟨u,hu⟩ := associated_of_dvd_dvd ab ba
  obtain ⟨c,_,hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  refine ⟨a,1,-c,by simp,?_⟩
  rw [map_neg,neg_mul]
  rw [← hc] at hu
  linear_combination hu

/-- Every three coefficients at a given exponent are a multiple of one fixed
vector, even when some entire coordinate polynomials vanish. -/
theorem common_direction {k : Type*} [Field k] (char : (3:k)≠0)
    {a b c : k[X]} (e : a^3+b^3+c^3=0) :
    ∃ h : k[X], ∃ u v w : k, a=C u*h ∧ b=C v*h ∧ c=C w*h := by
  by_cases ha : a=0
  · obtain ⟨h,u,v,f,g⟩ := two_terms (by simpa [ha] using e : b^3+c^3=0)
    exact ⟨h,0,u,v,by simp [ha],f,g⟩
  by_cases hb : b=0
  · obtain ⟨h,u,v,f,g⟩ := two_terms (by simpa [hb] using e : a^3+c^3=0)
    exact ⟨h,u,0,v,f,by simp [hb],g⟩
  by_cases hc : c=0
  · obtain ⟨h,u,v,f,g⟩ := two_terms (by simpa [hc] using e : a^3+b^3=0)
    exact ⟨h,u,v,0,f,g,by simp [hc]⟩
  obtain ⟨h,x,y,z,⟨ex,ey,ez⟩,hx,hy,hz⟩ :=
    fermatLastTheoremWith'_polynomial (le_refl 3) (by simpa using char) a b (-c)
      ha hb (neg_ne_zero.mpr hc) (by linear_combination e)
  obtain ⟨u,_,rfl⟩ := Polynomial.isUnit_iff.mp hx
  obtain ⟨v,_,rfl⟩ := Polynomial.isUnit_iff.mp hy
  obtain ⟨w,_,rfl⟩ := Polynomial.isUnit_iff.mp hz
  exact ⟨h,u,v,-w,ex,ey,by rw [map_neg,neg_mul]; linear_combination -ez⟩

theorem coefficient_minors {k : Type*} [Field k] (char : (3:k)≠0)
    {a b c : k[X]} (e : a^3+b^3+c^3=0) (i j : ℕ) :
    a.coeff i*b.coeff j=b.coeff i*a.coeff j ∧
    b.coeff i*c.coeff j=c.coeff i*b.coeff j ∧
    c.coeff i*a.coeff j=a.coeff i*c.coeff j := by
  obtain ⟨h,u,v,w,rfl,rfl,rfl⟩ := common_direction char e
  simp only [coeff_C_mul]
  exact ⟨by ring,by ring,by ring⟩

/-- A primitive cubic root of unity in a four-element field detects a pole on
the residual denominator whenever the monomial exponent is nonzero modulo three. -/
theorem exceptional_root {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (size : Fintype.card K=4) {ω : K} (ord : orderOf ω=3)
    {m : ℕ} (exp : ¬3∣m) {A B C D : K[X]}
    (eq : A^3+B^3+C^3=X^m*D^3) : D.eval ω=0 := by
  have cube (a : K) : a^3=0 ∨ a^3=1 := by
    by_cases h : a=0
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simpa [size] using FiniteField.pow_card_sub_one_eq_one a h)
  have neq : ω^m≠1 := fun h => exp (ord ▸ orderOf_dvd_of_pow_eq_one h)
  have nonzero : ω≠0 := by
    rintro rfl
    simp at ord
  have two : (1:K)+1=0 := by simpa [one_add_one_eq_two] using (CharP.cast_eq_zero K 2)
  by_contra hd
  have ee := congrArg (Polynomial.eval ω) eq
  simp only [eval_add,eval_pow,eval_mul,eval_X] at ee
  rw [(cube _).resolve_left (pow_ne_zero 3 hd),mul_one] at ee
  rcases cube (A.eval ω) with a|a <;> rcases cube (B.eval ω) with b|b <;>
    rcases cube (C.eval ω) with c|c <;> rw [a,b,c] at ee <;> simp only [zero_add,add_zero,two] at ee <;>
    first | exact neq ee.symm | exact (pow_ne_zero m nonzero) ee.symm

#print axioms common_direction
#print axioms coefficient_minors
#print axioms exceptional_root
end ThreeCubesResearch.FermatFace
