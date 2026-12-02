import SecantCenters

/-! Selecting the secant interpolation graph while retaining both specified
endpoints and scalars. -/
namespace ThreeCubesResearch.UniformCurve
open CubicPath SecantCenters CurveSpecialization Polynomial

private theorem at_integer (p : ℤ[X]) (t : ℤ) : aeval (t:ℂ) p=((p.eval t : ℤ):ℂ) :=
  eval₂_hom (p:=p) (Int.castRingHom ℂ) t

private theorem at_rat_map (p : ℤ[X]) (t : ℂ) :
    aeval t (p.map (Int.castRingHom ℚ))=aeval t p := by
  exact (aeval_eq_aeval_map (RingHom.ext_int _ _) p t).symm


theorem prescribed {n a b v₀ v₁ : ℤ} (A B : Point ℤ[X]) (P Q : Point ℤ)
    (ha : a≠0) (hb : b≠0) (hp : P 3≠0) (hq : Q 3≠0)
    (hA : ∀ t, On n (atParam A t)) (hB : ∀ t, On n (atParam B t))
    (h0 : chord n (atParam A 0) (atParam B v₀)=scale a P)
    (h1 : chord n (atParam A 1) (atParam B v₁)=scale b Q)
    (hfin : (exceptional n A B).Finite) :
    ∃ F : Point ℤ[X], (∀ t, On n (atParam F t)) ∧ atParam F 0=scale a P ∧
      atParam F 1=scale b Q ∧ ∀ i : Fin 3, IsCoprime ((F 3).map (Int.castRingHom ℚ))
        ((F i.castSucc).map (Int.castRingHom ℚ)) := by
  let line := fun z : ℂ => (v₀:ℂ)+((v₁:ℂ)-v₀)*z
  obtain ⟨k,hk⟩ := avoid_pairs _ hfin line
  let T : ℤ[X] := C v₀+C (v₁-v₀)*X+C k*X*(X-1)
  let B' : Point ℤ[X] := fun i => (B i).comp T
  let F := chord (C n) A B'
  have ev (t : ℤ) : atParam F t=chord n (atParam A t) (atParam B (T.eval t)) := by
    dsimp only [F]; rw [eval_chord]
    congr 1; funext i; simp [B',atParam,eval_comp]
  have hF (t : ℤ) : On n (atParam F t)  := ev t ▸ chord_on (hA t) (hB _)
  have e0 : atParam F 0=scale a P := by rw [ev]; simpa [T] using h0
  have e1 : atParam F 1=scale b Q := by rw [ev]; simpa [T] using h1
  refine ⟨F,hF,e0,e1,fun i => ?_⟩
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).2
  intro z
  rw [at_rat_map,at_rat_map]
  by_cases d0 : aeval z (F 3)=0
  · right
    have hn0 : z ≠ 0 := by
      rintro rfl
      have hh : aeval (0:ℂ) (F 3)=(((F 3).eval (0:ℤ) : ℤ):ℂ) := by simpa using at_integer (F 3) 0
      rw [hh,show (F 3).eval 0=a*P 3 from congrFun e0 3] at d0
      exact (mul_ne_zero ha hp) (by exact_mod_cast d0)
    have hn1 : z ≠ 1 := by
      rintro rfl
      have hh : aeval (1:ℂ) (F 3)=(((F 3).eval (1:ℤ) : ℤ):ℂ) := by simpa using at_integer (F 3) 1
      rw [hh,show (F 3).eval 1=b*Q 3 from congrFun e1 3] at d0
      exact (mul_ne_zero hb hq) (by exact_mod_cast d0)
    have eh : atComplex F z=chord (n:ℂ) (atComplex A z) (atComplex B (line z+(k:ℂ)*z*(z-1))) := by
      funext i
      simp [atComplex,F,chord,mix,B',aeval_comp,T,line]
    intro hi
    apply hk z hn0 hn1
    change badPoint (chord (n:ℂ) _ _)
    rw [← eh]
    exact ⟨d0,i,hi⟩
  · exact Or.inl d0

#print axioms prescribed
end ThreeCubesResearch.UniformCurve
