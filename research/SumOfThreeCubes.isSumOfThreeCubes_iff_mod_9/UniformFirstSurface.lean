import UniformFirstPath
import TangentPencil

/-! Surface identities for the actual target-specific first curves. -/
namespace ThreeCubesResearch.UniformFirstPath
open CubicPath UniformProjection TangentPencil

private def ev {R : Type*} [CommRing R] (j : ℕ) (i : Fin 4) (w : R) : R :=
  (coeffs j i).foldl (fun (a : R) (c : ℤ) => a*w+(c:R)) 0

set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
private theorem seed_identity {R : Type*} [CommRing R] (j : ℕ) (w : R) :
    ev j 0 w^3+ev j 1 w^3+ev j 2 w^3=w*(ev j 3 w)^3 := by
  have choose : coeffs j=SeedCoefficients.family1 ∨ coeffs j=SeedCoefficients.family2 ∨
      coeffs j=SeedCoefficients.family3 ∨ coeffs j=SeedCoefficients.family6 ∨
      coeffs j=SeedCoefficients.family12 := by unfold coeffs; split <;> simp
  rcases choose with e|e|e|e|e
  all_goals simp [ev,e,SeedCoefficients.family1,SeedCoefficients.family2,SeedCoefficients.family3,
    SeedCoefficients.family6,SeedCoefficients.family12,List.foldl] <;> ring

theorem on_seed {R : Type*} [CommRing R] (n : R) (j : ℕ) (t : R) : On n (seedAt n j t) := by
  have h (i : Fin 4) : seedAt n j t i=ev j i (n*t^3)*(if i=3 then t else 1) := rfl
  unfold On
  rw [h,h,h,h]
  simp only [show (0:Fin 4)≠3 by decide,show (1:Fin 4)≠3 by decide,show (2:Fin 4)≠3 by decide,
    if_false,if_true,mul_one]
  linear_combination seed_identity j (n*t^3)

theorem on_rich {R : Type*} [CommRing R] (n t : R) : On n (richAt n t) := by
  change (1+27*(n*t^3)^3)^3+(9*(n*t^3)-1-27*(n*t^3)^3)^3+
    (9*(n*t^3)-27*(n*t^3)^2)^3=n*(3*t-9*t*(n*t^3)+27*t*(n*t^3)^2)^3
  ring

theorem on_tan {R : Type*} [CommRing R] {n : R} {p : Point R} (hp : On n p) (b : R) :
    On n (tanAt n p b) := by
  let u : Point R := ![-b*p 1^2-p 2^2,b*p 0^2,p 0^2,0]
  have hu : mix n p u=0 := by simp [u,mix]; ring
  have eq : tanAt n p b=third n p u := by
    funext i
    change mix n u u*p i-3*mix n u p*u i=surface n u*p i-3*mix n u p*u i
    simp [mix,surface,u]; ring
  rw [eq]; exact third_on hp hu

theorem on_actual {R : Type*} [CommRing R] (n : R) (j : Fin 14) (x : R) : On n (actual n j x) := by
  by_cases f : seedIndex j=6
  · have h0 : seedIndex j≠0 := by omega
    simp only [actual,if_pos f,if_neg h0]
    apply chord_on (on_seed ..)
    have h := on_seed n (seedIndex j) ((chordScale j:R)*x)
    by_cases z : j=8
    · rw [if_pos z]; simp [On] at h ⊢; linear_combination h
    · rw [if_neg z]; simp [On] at h ⊢; linear_combination h
  · by_cases h0 : seedIndex j=0 <;> by_cases h2 : tangents j=2 <;> by_cases h1 : tangents j=1
    all_goals simp only [actual,f,h0,h1,h2,if_true,if_false]
    all_goals repeat' apply on_tan
    all_goals first | exact on_seed .. | exact on_rich ..

#print axioms on_actual
end ThreeCubesResearch.UniformFirstPath
