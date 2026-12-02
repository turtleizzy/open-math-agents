import PrescribedBoundaryPolar

/-! Identities for the variable Richmond starting point and the cubic-twist
change of coordinates in the rational cover of the diagonal surface. -/
namespace ThreeCubesResearch.RichmondUniformTwist
open CubicPath TangentPencil

variable {R : Type*} [CommRing R]

def H (t : R) := t^2-t+1

def richmond (T t : R) : Point R :=
  ![(1+T)*H T, 3*T-1-T^3, 3*T*(1-T), t*H T]

def twist (s : R) (P : Point R) : Point R := ![P 0,P 1,P 2,s*P 3]

theorem on_richmond {n T t : R} (value : n*t^3=9*T) : On n (richmond T t) := by
  dsimp [On,richmond,H]
  linear_combination -(T^2-T+1)^3*value

theorem twist_richmond (s T t : R) : twist s (richmond T t)=richmond T (s*t) := by
  funext i
  fin_cases i <;> simp [twist,richmond,mul_assoc]

theorem polar (s : R) (P Q : Point R) : mix 1 (twist s P) (twist s Q)=mix (s^3) P Q := by
  simp [mix,twist]
  ring

theorem norm (s : R) (P : Point R) : surface 1 (twist s P)=surface (s^3) P := by
  simp [surface,twist]
  ring

theorem tangent (s : R) (P U : Point R) :
    third 1 (twist s P) (twist s U)=twist s (third (s^3) P U) := by
  funext i
  change surface 1 (twist s U)*twist s P i-3*mix 1 (twist s U) (twist s P)*twist s U i=_
  rw [norm,polar]
  fin_cases i <;> simp [twist,third]
  ring

theorem secant (s : R) (P Q : Point R) :
    chord 1 (twist s P) (twist s Q)=twist s (chord (s^3) P Q) := by
  funext i
  change mix 1 (twist s Q) (twist s P)*twist s P i-mix 1 (twist s P) (twist s Q)*twist s Q i=_
  rw [polar,polar]
  fin_cases i <;> simp [twist,chord]
  ring

/-- Nonzero normal rows are transitive onto their orthogonal vectors under
evaluation of skew matrices. The explicit matrix uses a chosen pivot. -/
theorem skew_surjective {K : Type*} [Field K] {k : ℕ}
    (N v : Fin k → K) (j : Fin k) (unit : N j≠0) (orth : ∑ i, v i*N i=0) :
    ∃ A : Fin k → Fin k → K, (∀ i l, A i l= -A l i) ∧
      ∀ i, ∑ l, A i l*N l=v i := by
  classical
  let E : Fin k → K := fun i => if i=j then (N j)⁻¹ else 0
  have dual : ∑ l, E l*N l=1 := by
    simp [E,ite_mul,unit]
  refine ⟨fun i l => v i*E l-E i*v l,fun i l => by ring,fun i => ?_⟩
  simp_rw [sub_mul,mul_assoc]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,dual,orth]
  ring

#print axioms on_richmond
#print axioms twist_richmond
#print axioms polar
#print axioms norm
#print axioms tangent
#print axioms secant
#print axioms skew_surjective
end ThreeCubesResearch.RichmondUniformTwist
