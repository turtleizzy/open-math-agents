import Dec27SixthSmallTest
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! Exact criterion at every place on the family of primitive planes. -/
namespace ThreeCubesResearch.SixthPlane

variable {n m : ℤ} {p : ℕ} [Fact p.Prime]

private theorem divides {x : ℤ_[p]} (h : PadicInt.toZMod x=0) : (p:ℤ_[p])∣x := by
  rwa [←RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton] at h

theorem necessary (h : Free n) (e : Has ℤ_[p] n (U n m) (V n m))
    (hn : (n:ZMod p)=0) : ∃ x : ZMod p, x^3=2 := by
  obtain ⟨R,B,hRB⟩ := e
  obtain ⟨hu,hv⟩ := residue_direction n m (Or.inr hn)
  have eq : (PadicInt.toZMod R)^3-2*(PadicInt.toZMod B)^3=0 := by
    have hr := congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) hRB
    unfold form at hr
    simp only [map_intCast,map_add,map_mul,map_ofNat,map_pow,map_sub,hu,hv,hn] at hr
    linear_combination hr
  by_cases hb : PadicInt.toZMod B=0
  · have hr : PadicInt.toZMod R=0 := by
      rw [hb] at eq
      exact eq_zero_of_pow_eq_zero (n:=3) (by linear_combination eq)
    obtain ⟨r,hr⟩ := divides hr
    obtain ⟨b,hb⟩ := divides hb
    have f : (n:ℤ_[p]) = (p:ℤ_[p])^3*form (U n m:ℤ_[p]) (V n m) r b := by
      rw [←hRB,hr,hb]
      unfold form
      ring
    have e' := congrArg (PadicInt.toZModPow (p:=p) 3) f
    rw [map_intCast,map_mul,map_pow,map_natCast,←Nat.cast_pow,ZMod.natCast_self,zero_mul] at e'
    exact False.elim (free_mod h p e')
  · refine ⟨PadicInt.toZMod R/PadicInt.toZMod B,?_⟩
    rw [div_pow,div_eq_iff (pow_ne_zero _ hb)]
    exact sub_eq_zero.mp eq

theorem real_place (n m : ℤ) : Has ℝ n (U n m) (V n m) := by
  have u : (U n m:ZMod 2)≠0 := by
    rw [(residue_direction n m (p:=2) (Or.inl (by decide))).1]
    exact one_ne_zero
  have hu : U n m≠0 := by intro he;apply u;rw [he,Int.cast_zero]
  refine of_diagonal (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hu))
    (B:=0) (x:=Real.nthRoot 3 n) ?_
  have h : (Real.nthRoot 3 n)^3=(n:ℝ) := Real.pow_nthRoot _ (.inr (by decide))
  rw [h]
  ring

theorem all_iff (h : Free n) (m : ℤ) :
    (Has ℝ n (U n m) (V n m) ∧
      ∀ (p : ℕ) [Fact p.Prime], Has ℤ_[p] n (U n m) (V n m)) ↔ Eligible n := by
  refine ⟨?_,fun he => ⟨real_place _ _,exists_local he m⟩⟩
  rintro ⟨_,he⟩
  have ha := (LocalSolutions.padic_iff n).mp (by
    intro p inst
    obtain ⟨R,B,e⟩ := he p
    obtain ⟨eq,_⟩ := parametric (U n m:ℤ_[p]) (V n m) R B
    exact ⟨_,_,_,(eq.trans e).symm⟩)
  refine ⟨necessary2 h (he 2),necessary3 h (he 3),?_,?_,?_⟩
  · intro e
    exact ha (.inl ((ZMod.intCast_eq_intCast_iff _ _ 9).mp (by simpa using e)))
  · intro e
    exact ha (.inr ((ZMod.intCast_eq_intCast_iff _ _ 9).mp (by simpa using e)))
  · intro p hp _ hn
    let : Fact p.Prime := ⟨hp⟩
    exact necessary h (he p) hn

#print axioms all_iff
#print axioms integral
end ThreeCubesResearch.SixthPlane
