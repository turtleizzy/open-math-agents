import Dec29TensorFieldConjugates

/-! The cyclic field contains no new cube roots of rationals. -/
namespace ThreeCubesResearch.TensorField

open Polynomial
noncomputable section

theorem repr_K (r : K) :
    ∃ x y z : ℚ, r=(x:K)+y*α+z*α^2 := by
  have hp := irreducible.ne_zero
  obtain ⟨p,hp',e⟩ := (AdjoinRoot.powerBasis hp).exists_eq_aeval r
  rw [AdjoinRoot.powerBasis_gen] at e
  rw [AdjoinRoot.powerBasis_dim,deg_poly] at hp'
  refine ⟨p.coeff 0,p.coeff 1,p.coeff 2,?_⟩
  rw [e,as_sum_range_C_mul_X_pow' p hp']
  simp [Finset.sum_range_succ,α]

theorem trace_K (r : K) : ∃ q : ℚ, r+σ r+σ (σ r)=q := by
  obtain ⟨x,y,z,rfl⟩ := repr_K r
  refine ⟨3*x+3*y+9*z,?_⟩
  simp only [map_add,map_mul,map_pow,map_ratCast]
  rw [sigma_twice,sigma_root]
  push_cast
  linear_combination (2:K)*z*α*root_eq

theorem ground {x : K} {b : ℚ} (h : x^3=b) : ∃ q : ℚ, q^3=b := by
  obtain ⟨φ⟩ := real_place
  have he : σ x=x := by
    apply φ.injective
    apply (show Odd 3 by decide).pow_injective
    change φ (σ x)^3=φ x^3
    rw [← map_pow φ,← map_pow σ,← map_pow φ,h,map_ratCast]
  obtain ⟨c,hc⟩ := trace_K x
  rw [he,he] at hc
  have hr : x=((c/3:ℚ):K) := by push_cast;linear_combination hc/3
  refine ⟨c/3,?_⟩
  rw [hr] at h
  exact_mod_cast h

theorem three_rat (x : ℚ) : x^3≠3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro he
  have hv := congrArg (padicValRat 3) he
  have hs : padicValRat 3 (3:ℚ)=1 := by simpa using padicValRat.self (p:=3)
  rw [padicValRat.pow,hs] at hv
  norm_num at hv
  omega

theorem three (x : K) : x^3≠3 := by
  intro h
  obtain ⟨q,hq⟩ := ground (b:=3) (by simpa using h)
  exact three_rat q hq

#print axioms repr_K
#print axioms trace_K
#print axioms ground
#print axioms three
end

end ThreeCubesResearch.TensorField
