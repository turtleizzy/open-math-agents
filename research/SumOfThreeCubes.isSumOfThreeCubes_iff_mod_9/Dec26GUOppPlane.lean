import Dec26GUOppNorm

/-! The unrestricted integral parameters and a product of linear
polynomials in the pair sum. -/
namespace ThreeCubesResearch.GUOpp
section
variable {R : Type*} [CommRing R]

def left (s a b x y : R) := 6*s*(a*x+b*y)-a^3
def right (s a b x y : R) := (b*y-a*x)^3+6*s*x^3*(a*x-2*b*y)
def numP (s a b x y : R) := a*b*y-a^2*x+6*s*x^2
def numD (s a b x y : R) := b^2*y^2-a*b*x*y+a^2*x^2-6*s*x^3

variable (s a b x y : R)

theorem product :
    6*s*(numD s a b x y)^2-(numP s a b x y)^3=left s a b x y*right s a b x y := by
  unfold numD numP left right
  ring

theorem squares :
    numD s a b x y+numP s a b x y*x=b^2*y^2 ∧
    numD s a b x y-3*numP s a b x y*x+24*s*x^3=(b*y-2*a*x)^2 := by
  unfold numD numP
  constructor <;> ring
end

variable {s a b x y P D n : ℤ}

structure Plane (s a b x y P D : ℤ) : Prop where
  nz : b≠0
  last : 2*b^2*P=numP s a b x y
  diff : b^3*D=numD s a b x y

namespace Plane

theorem value (h : Plane s a b x y P D) :
    2*b^6*(3*s*D^2-4*P^3)=left s a b x y*right s a b x y := by
  rw [←product,←h.diff,←h.last]
  ring

theorem lift (h : Plane s a b x y P D) :
    b*D+2*P*x=y^2 ∧ b^3*D-6*b^2*P*x+24*s*x^3=(b*y-2*a*x)^2 := by
  obtain ⟨e,g⟩ := squares s a b x y
  rw [←h.diff,←h.last] at e g
  have hb := h.nz
  exact ⟨mul_left_cancel₀ (show b^2≠0 by positivity) (by linear_combination e),
    by linear_combination g⟩

theorem elliptic (h : Plane s a b x y P D) :
    (D*(b*y-2*a*x))^2=(y^3-6*P*x*y)^2-8*(4*P^3-3*s*D^2)*x^3 := by
  obtain ⟨e,g⟩ := h.lift
  have z : (b*D)^2*(b*D-6*P*x)=(y^2-2*P*x)^2*(y^2-8*P*x) := by
    rw [show b*D=y^2-2*P*x by linear_combination e]
    ring
  linear_combination z-D^2*g

theorem output (h : Plane s a b x y P D) (par : 2∣s+D)
    (level : 2*b^6*(4*n-s^3)=left s a b x y*right s a b x y) :
    ∃ X Y : ℤ, X+Y=s ∧ X-Y=D ∧ n=X^3+Y^3+(-P)^3 := by
  have hb := h.nz
  have eq := mul_left_cancel₀ (show 2*b^6≠0 by positivity) (level.trans h.value.symm)
  obtain ⟨X,hX⟩ := par
  refine ⟨X,s-X,by ring,by omega,?_⟩
  rw [show D=2*X-s by omega] at eq
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination eq

theorem universal (s P D : ℤ) (e : D≠0) :
    ∃ a b x y : ℤ, Plane s a b x y P D := by
  exact ⟨2*P,D,0,D,e,by unfold numP;ring,by unfold numD;ring⟩

#print axioms value
#print axioms elliptic
#print axioms output
end Plane
end ThreeCubesResearch.GUOpp
