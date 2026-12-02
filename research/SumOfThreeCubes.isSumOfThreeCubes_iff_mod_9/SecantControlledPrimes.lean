import Chart29Content
import PairSumFibers

/-! Five simple poles of the residual sextic give exact local prime powers
on the step from the sextic back to the P29 tangent section. -/
namespace ThreeCubesResearch.SecantControlledPrimes
open Polynomial Chart29Content

def polar (t : ℤ) :=
  55956937*(X t 1)^2-14232281*(Y t 1)^2-55648340*(Z t 1)^2-228*(D t 1)^2
def back (t : ℤ) :=
  55956937^2*X t 1+14232281^2*Y t 1+55648340^2*Z t 1-456*D t 1
def rawY (t : ℤ) := -14232281*polar t-back t*Y t 1

private def poly {R : Type*} [CommRing R] (t : R) : R :=
  -531412334095105760349958938*t^6+3936180020436192469624620840*t^5-
  10641191468046302187166401432*t^4+14368939126582940540610522624*t^3-
  11584509869544418031605797888*t^2+5319020330268212332912701696*t-
  1267848194778187456574021504

noncomputable def sextic : ℤ[X] := poly Polynomial.X

theorem eval_sextic (t : ℤ) : sextic.eval t = poly t := by
  simp [sextic,poly]

theorem chord_denominator (t : ℤ) : sextic.eval t=2*polar t-back t*D t 1 := by
  rw [eval_sextic]
  unfold poly polar back Chart29Content.X Y Z D F
  ring

private theorem derivative_at (t : ℤ) : sextic.derivative.eval t =
  -6*531412334095105760349958938*t^5+5*3936180020436192469624620840*t^4-
  4*10641191468046302187166401432*t^3+3*14368939126582940540610522624*t^2-
  2*11584509869544418031605797888*t+5319020330268212332912701696 := by
  simp [sextic,poly,derivative_mul,derivative_pow]
  ring

def Good (p : ℕ) (r : ℤ) : Prop :=
  ((sextic.eval r : ℤ) : ZMod p)=0 ∧ ((sextic.derivative.eval r : ℤ) : ZMod p)≠0 ∧
  ((D r 1 : ℤ) : ZMod p)≠0 ∧ ((rawY r : ℤ) : ZMod p)≠0

theorem simple_poles : Good 7 0 ∧ Good 13 1 ∧ Good 17 14 ∧ Good 19 17 ∧ Good 29 8 := by
  norm_num [Good,eval_sextic,derivative_at,poly,rawY,back,polar,Chart29Content.X,Y,Z,D,F]
  decide +kernel

/-- Given a simple pole, the raw denominator attains the exact prescribed
power of p over the p-adic integers while staying in the same parameter class. -/
theorem exact_local {p : ℕ} [Fact p.Prime] {r : ℤ} (h : Good p r) (k : ℕ) :
    ∃ t : ℤ_[p], sextic.aeval t = (p:ℤ_[p])^(k+1) ∧ PadicInt.toZMod t = r := by
  let f := sextic-C ((p:ℤ)^(k+1))
  have e : ((f.eval r:ℤ):ZMod p)=0 := by
    simp [f,h.1,Int.cast_sub,Int.cast_pow,pow_succ]
  have de : ((f.derivative.eval r:ℤ):ZMod p)≠0 := by
    dsimp only [f]
    rw [derivative_sub,derivative_C,sub_zero]
    exact h.2.1
  obtain ⟨t,eq,red⟩ := PairSumFibers.hensel_simple f r e de
  refine ⟨t,?_,red⟩
  simpa [f,sub_eq_zero] using eq

#print axioms simple_poles
#print axioms exact_local
end ThreeCubesResearch.SecantControlledPrimes
