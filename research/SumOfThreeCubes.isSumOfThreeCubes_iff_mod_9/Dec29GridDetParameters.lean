import Dec29GridDetMargin

/-! The two integral parameters of the equality locus. -/
namespace ThreeCubesResearch.GridDet

open Polynomial

variable {n a b g T W : ℤ}

theorem integral_T (hg : g≠0) (h : 2*n*g^3-9*g*a*b+2*b^3=0) :
    ∃ t : ℤ, t*g=2*b^2 := by
  have h' : ∃ t : ℤ, (t:ℚ)=2*b^2/(g:ℚ) := by
    apply IsIntegrallyClosed.isIntegral_iff.mp
    let f : Cubic ℤ := ⟨1,-9*a,0,8*n*b^3⟩
    refine ⟨f.toPoly,Cubic.monic_of_a_eq_one rfl,?_⟩
    simp only [f,Cubic.toPoly,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,
      algebraMap_int_eq,Int.coe_castRingHom]
    have hh := congrArg (Int.cast (R:=ℚ)) h
    have hq : (g:ℚ)≠0 := by exact_mod_cast hg
    push_cast at hh ⊢
    field_simp
    linear_combination 4*(b:ℚ)^3*hh
  obtain ⟨t,ht⟩ := h'
  exact ⟨t,by exact_mod_cast (eq_div_iff (by exact_mod_cast hg : (g:ℚ)≠0)).mp ht⟩

theorem companions (hb : b≠0) (hg : g≠0) (h : 2*n*g^3-9*g*a*b+2*b^3=0) :
    ∃ T W : ℤ, T+W=9*a ∧ T^2*W=8*n*b^3 ∧ T*W^2=8*n^2*g^3 := by
  obtain ⟨t,ht⟩ := integral_T hg h
  let s := 9*a-t
  have hs : s*b=2*n*g^2 := by
    apply mul_left_cancel₀ hg
    dsimp [s]
    linear_combination -h-b*ht
  refine ⟨t,s,by dsimp [s];ring,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    linear_combination s*(t*g+2*b^2)*ht+4*b^3*hs
  · apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    linear_combination t*(s*b+2*n*g^2)*hs+4*n^2*g^3*ht

#print axioms integral_T
#print axioms companions

end ThreeCubesResearch.GridDet
