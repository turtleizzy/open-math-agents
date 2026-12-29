import Mathlib

/-! A unit norm from adjoining a cube root of T has cubic residue. -/
namespace ThreeCubesResearch.ICN.Torus
open PowerSeries

abbrev S := PowerSeries ℚ

noncomputable def nm (a b c : S) : S := a^3+X*b^3+X^2*c^3-3*X*a*b*c

private theorem rotate {a b c u : S} (h : nm a b c=X*u) :
    ∃ d : S, nm b c d=u := by
  have h0:=congrArg constantCoeff h
  simp [nm] at h0
  obtain ⟨d,rfl⟩:=X_dvd_iff.mpr h0
  refine ⟨d,?_⟩
  apply mul_left_cancel₀ (X_ne_zero (R:=ℚ))
  unfold nm at *
  linear_combination h

theorem residue {a b c u : S} {d : ℕ} (h : nm a b c=X^d*u) :
    ∃ q : ℚ, q^3=constantCoeff u := by
  induction d generalizing a b c with
  | zero =>
    rw [pow_zero,one_mul] at h
    exact ⟨constantCoeff a,by rw [←h];simp [nm]⟩
  | succ d ih =>
    rw [pow_succ',mul_assoc] at h
    obtain ⟨z,hz⟩:=rotate h
    exact ih hz

private theorem nocube (q : ℚ) : q^3≠3 := by
  intro h
  have e:=congrArg Rat.num h
  rw [Rat.num_pow] at e
  change q.num^3=3 at e
  have le : q.num≤1 ∨ 2≤q.num := by omega
  rcases le with le | le
  · have c : q.num^3 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr le) (sq_nonneg (2*q.num+1))]
    omega
  · have c : (2:ℤ)^3≤q.num^3 := by gcongr
    omega

theorem no_flex_norm {a b c v : S} {d : ℕ} (v₀ : constantCoeff v= -1)
    (h : nm a b c=X^d*(3*v^2)) : False := by
  obtain ⟨q,e⟩:=residue h
  apply nocube q
  rw [map_mul,map_pow,v₀] at e
  norm_num at e
  exact e

theorem flex_product {R : Type*} [CommRing R] {x y z : R}
    (s : x+y=1) (c : x^3+y^3+z^3=0) :
    3*(x+z)*(y+z)=(1+z)^3 := by
  linear_combination -c + (x^2-x*y+y^2+x+y+1+3*z)*s

#print axioms residue
#print axioms no_flex_norm
#print axioms flex_product
end ThreeCubesResearch.ICN.Torus
