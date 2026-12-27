import Dec27UnscaledRow
import SpliceSupport
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Separating two norm polynomials while keeping their constant and leading
coefficients. The coefficient of degree one suffices. -/
namespace ThreeCubesResearch.Unscaled
open Polynomial

def path {R : Type*} [CommRing R] (a b w t : R) := a+b*t+w*t^2

noncomputable def poly (n a b w e : ℤ) : ℤ[X] :=
  path (C a) (C e) (C w) X ^ 3 + C (n*b^3)

theorem eval_poly (n a b w e t : ℤ) :
    (poly n a b w e).eval t = bin n (path a e w t) b := by simp [poly,path,bin]

private theorem extend (p : ℤ[X]) (t : ℂ) :
    aeval t (p.map (Int.castRingHom ℚ))=aeval t p :=
  (aeval_eq_aeval_map (RingHom.ext_int _ _) p t).symm

variable {g : ℤ[X]}

theorem separate (hg : g.eval 0 ≠ 0) (n a b w : ℤ) :
    ∃ e : ℤ, IsCoprime (g.map (Int.castRingHom ℚ))
      ((poly n a b w e).map (Int.castRingHom ℚ)) := by
  classical
  let f : ℤ[X] := X^3+C (n*b^3)
  have hf : f ≠ 0 := by
    intro h
    have e := congrArg (coeff · 3) h
    simp only [f,coeff_add,coeff_X_pow,coeff_C,coeff_zero] at e
    norm_num at e
  have ng : g≠0 := fun eq => hg (by rw [eq,eval_zero])
  let loc (u : ℂ × ℂ) := (u.2-a-w*u.1^2)/u.1
  have fin := ((g.aroots ℂ).finite_toSet.prod (f.aroots ℂ).finite_toSet).image loc
  have hc : Function.Injective (fun i : ℤ => (i:ℂ)) := Int.cast_injective
  obtain ⟨e,he⟩ := (fin.preimage hc.injOn).exists_notMem
  refine ⟨e,(isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).mpr ?_⟩
  intro z
  rw [extend,extend]
  by_cases u : aeval z g = 0
  · have nz : z≠0 := by
      rintro rfl
      have e0 : aeval ((0:ℤ):ℂ) g = ((g.eval 0 : ℤ):ℂ) :=
        eval₂_hom (p:=g) (Int.castRingHom ℂ) 0
      rw [Int.cast_zero,u] at e0
      exact hg (by exact_mod_cast e0.symm)
    right
    intro h
    apply he
    let y : ℂ := path a e w z
    have hy : aeval y f = 0 := by simpa [f,y,path,poly] using h
    refine ⟨(z,y),⟨mem_aroots.mpr ⟨ng,u⟩,mem_aroots.mpr ⟨hf,hy⟩⟩,?_⟩
    change (y-a-w*z^2)/z=e
    apply (div_eq_iff nz).mpr
    unfold y path
    ring
  exact Or.inl u

theorem along {f : ℤ[X]} (hg : g.eval 0 ≠ 0) (h0 : IsCoprime (g.eval 0) (f.eval 0))
    (hc : IsCoprime (g.map (Int.castRingHom ℚ)) (f.map (Int.castRingHom ℚ))) :
    ∃ r : ℤ, r≠0 ∧ ∀ t : ℤ, r ∣ t → IsCoprime (g.eval t) (f.eval t) := by
  have ng : g≠0 := fun eq => hg (by rw [eq,eval_zero])
  obtain ⟨r,nr,h⟩ := SpliceSupport.common_bound g f ng hc
  refine ⟨r,nr,fun t ht => ?_⟩
  apply isCoprime_of_dvd _ _ (fun z => nr (zero_dvd_iff.mp (h 0 t
    (zero_dvd_iff.mpr z.1) (zero_dvd_iff.mpr z.2))))
  intro p hp _ a b
  have d := (h p t a b).trans ht
  have u (f : ℤ[X]) : f.eval t ≡ f.eval 0 [ZMOD p] :=
    Int.modEq_iff_dvd.mpr ((show p∣0-t by simpa using d).trans (sub_dvd_eval_sub _ _ _))
  exact hp (h0.isUnit_of_dvd' ((u g).dvd_iff.mp a) ((u f).dvd_iff.mp b))

#print axioms separate
#print axioms along
end ThreeCubesResearch.Unscaled
