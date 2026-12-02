import CurveSpecialization
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Specializing a secant of two rational curves to an affine rational
point that avoids the coordinate lines at infinity modulo every prime. -/

namespace ThreeCubesResearch.SecantCenters

open CubicPath FlexAvoidance CurveSpecialization Polynomial

noncomputable def atComplex (F : Point ℤ[X]) (z : ℂ) : Point ℂ := fun i => aeval z (F i)

def badPoint (Q : Point ℂ) : Prop := Q 3=0 ∧ ∃ i : Fin 3, Q i.castSucc=0

def exceptional (n : ℤ) (A B : Point ℤ[X]) : Set (ℂ × ℂ) :=
  {w | badPoint (chord (n:ℂ) (atComplex A w.1) (atComplex B w.2))}

private theorem at_integer (p : ℤ[X]) (t : ℤ) : aeval (t:ℂ) p=((p.eval t : ℤ):ℂ) :=
  eval₂_hom (p:=p) (Int.castRingHom ℂ) t

private theorem at_rat_map (p : ℤ[X]) (t : ℂ) :
    aeval t (p.map (Int.castRingHom ℚ))=aeval t p := by
  exact (aeval_eq_aeval_map (RingHom.ext_int _ _) p t).symm

/-- A polynomial curve with two affine endpoints having coprime denominators
and no common geometric root of its denominator and any numerator. -/
def CoprimeCurve (n : ℤ) : Prop :=
  ∃ (F : Point ℤ[X]) (P Q : Point ℤ) (a b : ℤ),
    a≠0 ∧ b≠0 ∧ P 3≠0 ∧ Q 3≠0 ∧ IsCoprime (P 3) (Q 3) ∧
    (∀ t, On n (atParam F t)) ∧ atParam F 0=scale a P ∧ atParam F 1=scale b Q ∧
    IsCoprime ((F 3).map (Int.castRingHom ℚ)) ((numeratorProduct F).map (Int.castRingHom ℚ))

theorem center_of_curve {n m : ℤ} (hm : m≠0) (h : CoprimeCurve n) : GoodCenter n m := by
  obtain ⟨F,P,Q,a,b,ha,hb,hP,_,hc,hF,h0,h1,hgeom⟩ := h
  exact FlexAvoidance.of_endpoints hm F P Q hF h0 h1 ha hb hP hc hgeom

theorem curve_of_secants {n a b v₀ v₁ : ℤ} (A B : Point ℤ[X]) (P Q : Point ℤ)
    (ha : a≠0) (hb : b≠0) (hp : P 3≠0) (hq : Q 3≠0) (hc : IsCoprime (P 3) (Q 3))
    (hA : ∀ t, On n (atParam A t)) (hB : ∀ t, On n (atParam B t))
    (h0 : chord n (atParam A 0) (atParam B v₀)=scale a P)
    (h1 : chord n (atParam A 1) (atParam B v₁)=scale b Q)
    (hfin : (exceptional n A B).Finite) : CoprimeCurve n := by
  let line := fun z : ℂ => (v₀:ℂ)+((v₁:ℂ)-v₀)*z
  obtain ⟨k,hk⟩ := avoid_pairs _ hfin line
  let T : ℤ[X] := C v₀+C (v₁-v₀)*X+C k*X*(X-1)
  let B' : Point ℤ[X] := fun i => (B i).comp T
  let F := chord (C n) A B'
  have ev (t : ℤ) : atParam F t=chord n (atParam A t) (atParam B (T.eval t)) := by
    dsimp only [F]; rw [eval_chord]
    congr 1; funext i; simp [B',atParam,eval_comp]
  have hF (t : ℤ) : On n (atParam F t) := ev t ▸ chord_on (hA t) (hB _)
  have e0 : atParam F 0=scale a P := by rw [ev]; simpa [T] using h0
  have e1 : atParam F 1=scale b Q := by rw [ev]; simpa [T] using h1
  refine ⟨F,P,Q,a,b,ha,hb,hp,hq,hc,hF,e0,e1,?_⟩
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
    have nz (i : Fin 3) : aeval z (F i.castSucc)≠0 := by
      intro hi
      apply hk z hn0 hn1
      change badPoint (chord (n:ℂ) _ _)
      rw [← eh]
      exact ⟨d0,i,hi⟩
    simpa [numeratorProduct] using mul_ne_zero (mul_ne_zero (nz 0) (nz 1)) (nz 2)
  · exact Or.inl d0

theorem of_curves {n m a b v₀ v₁ : ℤ} (hm : m≠0) (A B : Point ℤ[X]) (P Q : Point ℤ)
    (ha : a≠0) (hb : b≠0) (hp : P 3≠0) (hq : Q 3≠0) (hc : IsCoprime (P 3) (Q 3))
    (hA : ∀ t, On n (atParam A t)) (hB : ∀ t, On n (atParam B t))
    (h0 : chord n (atParam A 0) (atParam B v₀)=scale a P)
    (h1 : chord n (atParam A 1) (atParam B v₁)=scale b Q)
    (hfin : (exceptional n A B).Finite) : GoodCenter n m :=
  center_of_curve hm (curve_of_secants A B P Q ha hb hp hq hc hA hB h0 h1 hfin)

end ThreeCubesResearch.SecantCenters
