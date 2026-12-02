import QuadraticNormSlices

/-! The known cubic residual divisor and its three exact Eisenstein traces. -/

namespace ThreeCubesResearch.QuadraticNormSlices

variable {R : Type*} [CommRing R]

def nextThird (m T v : R) := T+6*(T^3+m)*v
def factorX (T u v : R) := 1+3*v*(3*T^2-u)
def factorY (u v : R) := -6*u*v

theorem cofactor_norm (m T u v : R) (hu : u^2=T*(T^3+4*m)+8*(T^3+m)^2*v) :
    (nextThird m T v)^3+m=(T^3+m)*UniformNormSlices.norm (factorX T u v) (factorY u v) := by
  unfold nextThird factorX factorY UniformNormSlices.norm
  linear_combination -(27*(T^3+m)*v^2)*hu

theorem traces (T u v : R) :
    factorX T u v+factorY u v=1+9*v*(T^2-u) ∧
    factorX T u v-2*factorY u v=1+9*v*(T^2+u) ∧
    factorY u v-2*factorX T u v= -2-18*T^2*v := by
  unfold factorX factorY
  exact ⟨by ring,by ring,by ring⟩

/-- None of the unit associates of the displayed norm cofactor has the
required trace under these large-seed bounds. The statement does not impose
any restriction on other representations of the same norm. -/
theorem large_trace_gap (m T u v M : ℤ)
    (modThree : M%3=1) (pos : 2<M) (bound : T^2<M)
    (lower : 0≤T*(T^3+4*m)) (upper : T*(T^3+4*m)<8*M^2)
    (hu : u^2=T*(T^3+4*m)+8*M^2*v) :
    ∀ a ∈ [factorX T u v+factorY u v, factorX T u v-2*factorY u v,
           factorY u v-2*factorX T u v], a≠M ∧ a≠ -M := by
  have v0 : 0≤v := by
    by_contra! neg
    have step : 0≤8*M^2*(-v-1) := mul_nonneg (by positivity) (by omega)
    nlinarith [sq_nonneg u]
  rw [(traces T u v).1,(traces T u v).2.1,(traces T u v).2.2]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  by_cases vz : v=0
  · subst v
    rcases ha with rfl|rfl|rfl <;> constructor <;> omega
  have v1 : 1≤v := by omega
  have vu : 2*M≤|u| := by
    by_contra! sm
    have sqbound := mul_self_lt_mul_self (abs_nonneg u) sm
    have uu : |u| * |u| = u^2 := by rw [←sq, sq_abs]
    have big : 0≤8*M^2*(v-1) := mul_nonneg (by positivity) (by omega)
    nlinarith
  have out (b : ℤ) (hs : b≤-M-1 ∨ M+1≤b) : 1+9*v*b≠M ∧ 1+9*v*b≠ -M := by
    rcases hs with lo|hi
    · have prod : 0≤(v-1)*(-b) := mul_nonneg (by omega) (by omega)
      constructor <;> intro eq <;> nlinarith
    · have prod : 0≤(v-1)*b := mul_nonneg (by omega) (by omega)
      constructor <;> intro eq <;> nlinarith
  have Tpos : 0≤T^2 := sq_nonneg T
  rcases ha with rfl|rfl|rfl
  · apply out; rcases le_or_gt 0 u with z|z
    · rw [abs_of_nonneg z] at vu;omega
    · rw [abs_of_neg z] at vu;omega
  · apply out; rcases le_or_gt 0 u with z|z
    · rw [abs_of_nonneg z] at vu;omega
    · rw [abs_of_neg z] at vu;omega
  · have prod : 0≤T^2*v := by positivity
    constructor
    · intro eq;nlinarith
    · intro eq
      have e : M=2+3*(6*(T^2*v)) := by linarith
      omega

#print axioms cofactor_norm
#print axioms traces
#print axioms large_trace_gap

end ThreeCubesResearch.QuadraticNormSlices
