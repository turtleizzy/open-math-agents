import Dec27MxResolve
import FiniteDenominators

/-! A rational point gives the initial row, with nonzero factors. -/
namespace ThreeCubesResearch.GUCone.Approx

def K (x y z : ℤ) := -(x+y)*(x^2-x*z+z^2)
def Q (x y z : ℤ) := (x+y-z)^2+3*(x+y-z)*z-3*x*(x+y)

structure Input (m n D x y z : ℤ) : Prop where
  sum : x^3+y^3+z^3=D^3*n
  unitD : IsCoprime m D
  nonH : -(x+y)≠0
  nonK : K x y z≠0
  nonQ : Q x y z≠0

variable {x y z D n m : ℤ}

theorem Input.row (o : Input m n D x y z) :
    Flex (D^3*n) (K x y z) (Q x y z) z (x+y-z) (x*(x+y)) := by
  constructor
  · unfold K Q
    linear_combination o.sum
  · unfold Q
    ring

theorem initial_norm (x y z : ℤ) :
    K x y z*(-(x+y))=Norm (z+(x+y-z)) z (x*(x+y)) := by
  unfold K Norm
  ring

private theorem arrange (hs : x^3+y^3+z^3=D^3*n)
    (hc : ∀ u : ℤ, u^3≠D^3*n) (hd : IsCoprime m D)
    (hq : Q x y z≠0) : Input m n D x y z := by
  have hg : -(x+y)≠0 := by
    intro e
    apply hc z
    rw [←hs,show y= -x by omega]
    ring
  refine ⟨hs,hd,hg,mul_ne_zero hg ?_,hq⟩
  intro h
  have hx : x=0 := by nlinarith [sq_nonneg (x-z),sq_nonneg z]
  have hz : z=0 := by rw [hx] at h;nlinarith
  apply hc y
  simpa [hx,hz] using hs

private theorem collision (h : Q x y z=0) (h' : Q y x z=0) :
    x=y ∨ y= -x := by
  have e : (x-y)*(x+y)=0 := by
    unfold Q at h h'
    have he : 3*((x-y)*(x+y))=0 := by linear_combination h'-h
    omega
  rcases mul_eq_zero.mp e with e|e <;> omega

theorem enter (hn : n≠0) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (hm : 0 < m) : ∃ D x y z : ℤ, Input m n D x y z := by
  obtain ⟨D,hD,hd,x,y,z,h⟩ := FiniteDenominators.avoid n ha m.natAbs (by omega)
  rw [Int.natCast_natAbs,abs_of_pos hm] at hd
  have nz := mul_ne_zero (pow_ne_zero 3 hD.ne') hn
  by_cases hc : ∃ a : ℤ, a^3=D^3*n
  · obtain ⟨a,ea⟩ := hc
    have ne : a≠0 := by intro e;rw [←ea,e] at nz;exact nz (by ring)
    refine ⟨D,a,2*a,-2*a,?_,hd,?_,?_,?_⟩
    · linear_combination ea
    · omega
    · rw [show K a (2*a) (-2*a)= -21*a^3 by unfold K;ring]
      exact mul_ne_zero (by decide) (pow_ne_zero 3 ne)
    · rw [show Q a (2*a) (-2*a)= -14*a^2 by unfold Q;ring]
      exact mul_ne_zero (by decide) (pow_ne_zero 2 ne)
  push Not at hc
  by_cases h₁ : Q x y z=0
  case neg => exact ⟨D,x,y,z,arrange h.symm hc hd h₁⟩
  by_cases h₂ : Q y x z=0
  case neg => exact ⟨D,y,x,z,arrange (by linear_combination -h) hc hd h₂⟩
  by_cases h₃ : Q x z y=0
  case neg => exact ⟨D,x,z,y,arrange (by linear_combination -h) hc hd h₃⟩
  by_cases h₄ : Q z x y=0
  case neg => exact ⟨D,z,x,y,arrange (by linear_combination -h) hc hd h₄⟩
  exfalso
  rcases collision h₁ h₂ with he|he
  · rcases collision h₃ h₄ with hf|hf
    · have e : -2*x^2=0 := by rw [←he,←hf] at h₁;unfold Q at h₁;linear_combination h₁
      have hx : x=0 := by nlinarith
      exact nz (by rw [h,←he,←hf,hx];ring)
    · exact hc y (by rw [h,hf];ring)
  · exact hc z (by rw [h,he];ring)

#print axioms enter
end ThreeCubesResearch.GUCone.Approx
