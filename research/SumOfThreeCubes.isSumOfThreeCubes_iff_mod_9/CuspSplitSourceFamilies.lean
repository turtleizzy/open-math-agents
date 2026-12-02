import CuspSplitDirections

/-! Two varying-source families of actual integral residual intersections
on the original three-cubes level. -/
namespace ThreeCubesResearch.CuspSplitSourceFamilies
open CuspSplitDirections

def cubes (x y z : ℤ) : ℤ := x^3+y^3+z^3

/-- A line parallel to the primitive direction (-9,10,-7) on the X9 cusp.
The middle old point has denominator exactly three. -/
theorem cusp_family (k : ℤ) :
    let m := 9*k
    let t := 2*m
    let g := 810*t^2-1
    let h := 14-800*t
    let s := 32*g
    let x := 55*g+h
    let y := -40*g+27*t*h
    let z := 47*g
    let w := -3*(7410*m^2+750*m+19)
    let a := 3*x-9*s
    let b := 3*y+10*s
    let c := 3*z-7*s
    cubes a b c = 27*cubes x y z ∧
    cubes (x-9*w) (y+10*w) (z-7*w) = cubes x y z ∧
    (9:ℤ) ∣ cubes x y z-3 ∧ ¬(3:ℤ) ∣ b := by
  dsimp only [cubes]
  refine ⟨by ring, by ring, ?_, ?_⟩ <;> ring_nf <;> omega

def step (k : ℤ) : ℤ := 585*k
def G (k : ℤ) : ℤ := 1-189*(step k)^2
def H (k : ℤ) : ℤ := 18-182*(step k)
def x (k : ℤ) : ℤ := -13*G k+H k
def y (k : ℤ) : ℤ := 5*G k+9*step k*H k
def z (k : ℤ) : ℤ := -10*G k
def s (k : ℤ) : ℤ := 8*G k
def a (k : ℤ) : ℤ := 3*x k+3*s k
def b (k : ℤ) : ℤ := 3*y k-7*s k
def c (k : ℤ) : ℤ := 3*z k+s k
def w (k : ℤ) : ℤ := -12*(117*k)*(197*step k-25)

theorem changed_direction (k : ℤ) :
    cubes (a k) (b k) (c k) = 27*cubes (x k) (y k) (z k) ∧
    cubes (x k+3*w k) (y k-7*w k) (z k+w k) = cubes (x k) (y k) (z k) ∧
    (9:ℤ) ∣ cubes (x k) (y k) (z k)-6 ∧ ¬(3:ℤ) ∣ b k := by
  dsimp [cubes,a,b,c,x,y,z,s,w,G,H,step]
  refine ⟨by ring, by ring, ?_, ?_⟩ <;> ring_nf <;> omega

theorem changed_source_blocked (k u v : ℤ)
    (h₁₃ : ¬(13:ℤ) ∣ u ∨ ¬(13:ℤ) ∣ v)
    (h₃ : ¬(3:ℤ) ∣ u ∨ ¬(3:ℤ) ∣ v) :
    ¬ IsSquare (cusp (a k) (b k) (c k) u v) ∧
    ¬ IsSquare (cusp (a k) (c k) (b k) u v) := by
  constructor
  · have ht : ((step k : ℤ) : ZMod 13) = 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
      exact ⟨45*k, by dsimp [step]; ring⟩
    apply obstruction_thirteen _ _ _ h₁₃
    all_goals dsimp only [a,b,c,x,y,z,s,G,H]; push_cast; rw [ht]; decide
  · let d := 777*(step k)^2 + 54*step k - 7
    have ha : a k = 3*(x k+s k) := by dsimp [a]; ring
    have hb : b k = -(c k)+9*d := by dsimp [d,b,c,x,y,z,s,G,H,step]; ring
    rw [ha, hb]
    apply obstruction_three (hprim:=h₃)
    all_goals dsimp [d,c,z,s,G,step]; ring_nf; omega

#print axioms cusp_family
#print axioms changed_direction
#print axioms changed_source_blocked
end ThreeCubesResearch.CuspSplitSourceFamilies
