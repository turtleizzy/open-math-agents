import CubicGapNodalUniversalData
import Mathlib.Algebra.Polynomial.Roots

/-! The algebraic residual law extends to every pair on the nodal pencil,
including tangent limits and all the exceptional-conic parameter pairs. -/
namespace ThreeCubesResearch.CubicGapNodalUniversalChord
open CubicPath CubicGapExceptionalNodalChord CubicGapNodalUniversalData Polynomial
noncomputable section

theorem all_pairs {K : Type*} [Field K] [CharZero K] (n a b c d k : K) (O U V : Point K)
    (kn : k≠0) (disc : (b*k+d)^2-k*(a*k+c)^2≠0)
    (surface : ∀ i j : K, On n (point a b c d k O U V i j)) (x y s t : K) (i j : Fin 4) :
    minor n a b c d k O U V x y s t i j=0 := by
  obtain ⟨x₀,y₀,s₀,t₀,h₀⟩ := exists_good a b c d k kn disc
  let slide (v w : K) : K[X] := C v+(C w-C v)*X
  let X₁ := slide x x₀
  let Y₁ := slide y y₀
  let S₁ := slide s s₀
  let T₁ := slide t t₀
  let G := good (C a) (C b) (C c) (C d) (C k) X₁ Y₁ S₁ T₁
  let H := minor (C n) (C a) (C b) (C c) (C d) (C k)
    (C ∘ O) (C ∘ U) (C ∘ V) X₁ Y₁ S₁ T₁ i j
  have atG (r : K) : G.eval r = good a b c d k (X₁.eval r) (Y₁.eval r) (S₁.eval r) (T₁.eval r) := by
    simpa only [G,coe_evalRingHom,eval_C] using map_good (evalRingHom r) (C a) (C b) (C c) (C d) (C k) X₁ Y₁ S₁ T₁
  have atH (r : K) : H.eval r = minor n a b c d k O U V (X₁.eval r) (Y₁.eval r) (S₁.eval r) (T₁.eval r) i j := by
    have back (T : Point K) : (eval r) ∘ (C ∘ T)=T := by funext h; simp
    simpa only [H,coe_evalRingHom,eval_C,back] using map_minor (evalRingHom r) (C n) (C a) (C b) (C c) (C d) (C k)
      (C ∘ O) (C ∘ U) (C ∘ V) X₁ Y₁ S₁ T₁ i j
  have vanish : G*H=0 := by
    apply zero_of_eval_zero
    intro r
    rw [eval_mul,atG,atH]
    by_cases h : good a b c d k (X₁.eval r) (Y₁.eval r) (S₁.eval r) (T₁.eval r)=0
    · simp [h]
    · rw [generic_minor n a b c d k O U V surface _ _ _ _ h i j,mul_zero]
  have g1 : G.eval 1≠0 := by simpa [atG,X₁,Y₁,S₁,T₁,slide] using h₀
  have hn : H=0 := (mul_eq_zero.mp vanish).resolve_left (fun z => g1 (by simp [z]))
  have zero : H.eval 0=0 := by simp [hn]
  simpa [atH,X₁,Y₁,S₁,T₁,slide] using zero

#print axioms all_pairs
end
end ThreeCubesResearch.CubicGapNodalUniversalChord
