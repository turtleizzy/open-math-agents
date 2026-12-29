import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Algebra for degree-six maps from elliptic curves to a cubic level. -/
namespace ThreeCubesResearch.AGI.Six

variable {R : Type*} [CommRing R]

theorem level (x y : R) :
    (x+y)^3 + 3*(x+y)*(x-y)^2 = 4*(x^3+y^3) := by ring

theorem reduce (y e U V T c D X z N : R) :
    let B := 4*X^3+3*V^2+e
    let A := 6*U*V-B*T+12*z*X^2+4*D
    let J := c*B+3*U^2+4*D*T+12*z^2*X
    e*y^3+3*y*(U+V*y)^2+4*(X*y+z)^3-4*N =
      (y^2+T*y-c)*(B*y-4*D)+y*(A*y+J)+4*(z^3-N-c*D) := by
  dsimp
  ring

theorem reflect (x k t c₁ c₀ : ℚ) :
    let c := fun x : ℚ => -(4/3)*x^3+k*x^2+c₁*x+c₀
    let D := -(9/16)*c (-x)
    let N := t^3+(9/16)*c₀^2
    let P₄ := -(8/3)*c₁-k^2-(16/3)*t
    let P₂ := c₁^2-2*k*c₀-(16/3)*t^2
    (x^2+t)^3-N-c x*D = -(9/16)*(P₄*x^4+P₂*x^2) := by
  dsimp
  ring

theorem zero_k (t c₁ : ℚ) (h₁ : -(8/3)*c₁-(16/3)*t = 0)
    (h₂ : c₁^2-(16/3)*t^2 = 0) : t = 0 ∧ c₁ = 0 := by
  have he : c₁ = -2*t := by linarith
  rw [he] at h₂
  have ht : t = 0 := by nlinarith [sq_nonneg t]
  exact ⟨ht, by linarith⟩

def formT (k v h : ℚ) :=
  (16*h*v-k^2+4*k*v^2-8*k*v+2*v^4-8*v^3+20*v^2-12*v)/16

theorem eliminate (k v h d b c₁ t : ℚ)
    (h₅ : -4*(4*d+k+v^2-2*v+3) = 0)
    (h₃ : -4*b+24*d*v-12*d-8*h+6*k*v+6*v^3-15*v^2+18*v-3 = 0)
    (h₄ : -4*c₁-16*d^2+12*d*k+12*d-8*h*v+3*k^2+3*k*v^2-6*k*v+18*k
      +3*v^2-12*v+18 = 0)
    (hp : -(8/3)*c₁-k^2-(16/3)*t = 0) :
    d = -(k+v^2-2*v+3)/4 ∧ b = -(8*h-3*k+6*v-6)/4 ∧ t = formT k v h := by
  have hd : d = -(k+v^2-2*v+3)/4 := by linarith
  rw [hd] at h₃ h₄
  refine ⟨hd, ?_, ?_⟩
  · linear_combination -h₃/4
  · unfold formT
    linear_combination h₄/8 - 3*hp/16

theorem exception_values (k v h : ℚ)
    (hex : v = 0 ∨ (v = 2 ∧ 4*h+3 = 0) ∨
      (2*k = v^2-2*v ∧ 8*h+3*v^3-12*v^2+18*v-6 = 0)) :
    formT k v h = -k^2/16 ∨ formT k v h = -9*k^2/16 := by
  unfold formT
  rcases hex with hv | ⟨hv,hh⟩ | ⟨hk,hh⟩
  · left
    rw [hv]
    ring
  · left
    rw [hv]
    linear_combination hh/2
  · right
    have hk' : k = (v^2-2*v)/2 := by linarith
    rw [hk']
    linear_combination v*hh/8

theorem exception_level (k t c₁ c₀ : ℚ) (hk : k ≠ 0)
    (hp : -(8/3)*c₁-k^2-(16/3)*t = 0)
    (hq : c₁^2-2*k*c₀-(16/3)*t^2 = 0)
    (ht : t = -k^2/16 ∨ t = -9*k^2/16) :
    t^3+(9/16)*c₀^2 = 0 := by
  rcases ht with ht | ht
  · rw [ht] at hp hq ⊢
    have hc : c₁ = -k^2/4 := by linarith
    rw [hc] at hq
    have hd : c₀ = k^3/48 := by
      apply mul_left_cancel₀ hk
      linear_combination -hq/2
    rw [hd]
    ring
  · rw [ht] at hp hq ⊢
    have hc : c₁ = 3*k^2/4 := by linarith
    rw [hc] at hq
    have hd : c₀ = -9*k^3/16 := by
      apply mul_left_cancel₀ hk
      linear_combination -hq/2
    rw [hd]
    ring

#print axioms level
#print axioms reduce
#print axioms reflect
#print axioms zero_k
#print axioms eliminate
#print axioms exception_values
#print axioms exception_level
end ThreeCubesResearch.AGI.Six
