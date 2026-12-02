import RationalPolynomialGluing

/-! A polynomial family on the exact level n joins two rational points.
Coprime clearing denominators of the endpoint values suffice to obtain
an integer point on the same level, even at rational parameter inputs. -/
namespace ThreeCubesResearch.FixedTargetRationalGluing
open Polynomial

theorem parameter (f : Fin 3 → ℚ[X]) (s t : ℚ) (a b : ℤ)
    (cop : IsCoprime a b)
    (left : ∀ i, ∃ x : ℤ, (a:ℚ)*(f i).eval s=(x:ℚ))
    (right : ∀ i, ∃ x : ℤ, (b:ℚ)*(f i).eval t=(x:ℚ)) :
    ∃ v : ℤ, ∃ w : Fin 3 → ℤ, ∀ i, (f i).eval (s+(t-s)*(v:ℚ))=(w i:ℚ) := by
  let u (v : ℤ) := s+(t-s)*(v:ℚ)
  let F (i : Fin 3) := (f i).comp (C s+C (t-s)*X)
  obtain ⟨H,nh,P,ep⟩ := RationalPolynomialGluing.clear_vector F
  have e (i : Fin 3) (v : ℤ) : (((P i).eval v:ℤ):ℚ)=(H:ℚ)*(f i).eval (u v) := by
    simpa [F,u] using ep i v
  have clear (v c : ℤ) (endpt : ∀ i, ∃ x : ℤ, (c:ℚ)*(f i).eval (u v)=(x:ℚ)) :
      ∀ i, (H:ℤ)∣c*(P i).eval v := by
    intro i
    obtain ⟨x,ex⟩ := endpt i
    refine ⟨x,?_⟩
    apply (Int.cast_injective (α:=ℚ))
    push_cast
    rw [e,←ex]
    ring
  obtain ⟨v,hv⟩ := PolynomialDenominatorGluing.two_endpoints P H nh cop
    (clear 0 a (by simpa [u] using left)) (clear 1 b (by simpa [u] using right))
  choose w hw using hv
  refine ⟨v,w,fun i => ?_⟩
  have ep := e i v
  rw [hw i,Int.cast_mul,Int.cast_natCast] at ep
  exact mul_left_cancel₀ (by exact_mod_cast nh : (H:ℚ)≠0) ep.symm

theorem same_level (n : ℤ) (f : Fin 3 → ℚ[X])
    (level : ∀ t : ℚ, ∑ i,((f i).eval t)^3=(n:ℚ)) (s t : ℚ) (a b : ℤ)
    (cop : IsCoprime a b)
    (left : ∀ i, ∃ x : ℤ, (a:ℚ)*(f i).eval s=(x:ℚ))
    (right : ∀ i, ∃ x : ℤ, (b:ℚ)*(f i).eval t=(x:ℚ)) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  obtain ⟨v,w,hw⟩ := parameter f s t a b cop left right
  refine ⟨w 0,w 1,w 2,?_⟩
  have h := level (s+(t-s)*(v:ℚ))
  simp only [Fin.sum_univ_three,hw] at h
  exact_mod_cast h

#print axioms parameter
#print axioms same_level
end ThreeCubesResearch.FixedTargetRationalGluing
