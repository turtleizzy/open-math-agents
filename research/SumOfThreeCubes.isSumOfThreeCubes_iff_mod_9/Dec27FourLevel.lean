import Dec27FourIntegral
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-!
The required level depends on the first line and the common scale.
The other lines give integrality by a quadratic test.
-/
noncomputable section
namespace ThreeCubesResearch.FourChords
open SumOfThreeCubes

def out (v t : ℚ) (a : Line) := (a.atSum t+v*t)/2
def total (v t : ℚ) (a : Line) := (v*t-a.atSum t)/2
def level (D v t : ℚ) (a : Line) :=
  (total v t a)^3 - v*(t^3+3*t*(a.atSum t)^2-4*D)/4

variable {D : ℚ} {a b c d : Line}

private theorem newton {v t a b c d : ℚ}
    (h1 : a+b+c+d = -2*v*t) (h3 : 3*triples a b c d = 2*v*(4*D-t^3)) :
    ((a+v*t)/2)^3+((b+v*t)/2)^3+((c+v*t)/2)^3+((d+v*t)/2)^3 =
      v*D+v*(v^2-1)*t^3/4 := by
  have e : d= -2*v*t-a-b-c := by linear_combination h1
  rw [e] at h3 ⊢
  unfold triples at h3
  linear_combination h3 / 8

theorem Five.cubic (h : Five D a b c d) (hD : D≠0) (t : ℚ) :
    let v := scale a b c d
    (out v t a)^3+(out v t b)^3+(out v t c)^3+(out v t d)^3 =
      v*D+v*(v^2-1)*t^3/4 :=
  newton (h.first hD t) (h.third hD t)

theorem Five.target (h : Five D a b c d) (hD : D≠0) (t : ℚ) :
    let v := scale a b c d
    out v t b+out v t c+out v t d=total v t a ∧
      (out v t b)^3+(out v t c)^3+(out v t d)^3=level D v t a := by
  let v := scale a b c d
  constructor
  · unfold out total
    linear_combination (h.first hD t)/2
  · have e := h.cubic hD t
    dsimp only at e
    unfold level total out
    unfold out at e
    linear_combination e

theorem Five.integral (h : Five D a b c d) (hD : D≠0)
    {n s q : ℤ} {t v : ℚ} (hv : v=scale a b c d)
    (hn : level D v t a=n) (hs : total v t a=s)
    (hq : (out v t b)^2+(out v t c)^2+(out v t d)^2=q) :
    IsSumOfThreeCubes n := by
  subst v
  obtain ⟨e,f⟩ := h.target hD t
  obtain ⟨x,y,z,hx,hy,hz⟩ := power_sums (e.trans hs) hq (f.trans hn)
  have g := f.trans hn
  rw [hx,hy,hz] at g
  exact ⟨x,y,z,by exact_mod_cast g.symm⟩

#print axioms Five.cubic
#print axioms Five.target
#print axioms Five.integral
end ThreeCubesResearch.FourChords
