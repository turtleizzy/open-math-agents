import Dec27IDAffine

/-! An affine translation of an input of general denominator, with all
three coordinates allowed to shift. -/
namespace ThreeCubesResearch.ID.Translate

variable {n G δ a b c u v w k h : ℤ}

structure Jet (n G δ a b c u v w : ℤ) : Prop where
  source : a^3+b^3+c^3=δ^3*n
  base : u^3+v^3+w^3=G
  first : u^2*a+v^2*b+w^2*c=δ*G
  second : u*a^2+v*b^2+w*c^2=3*δ^2*G

theorem Jet.transfer (j : Jet n G δ a b c u v w) (e : n*(k-δ*h)=27*k*G) :
    (3*k*u+h*a)^3+(3*k*v+h*b)^3+(3*k*w+h*c)^3=n*k^3 := by
  linear_combination h^3*j.source + 27*k^3*j.base + 27*k^2*h*j.first +
    9*k*h^2*j.second - (k^2+δ*k*h+δ^2*h^2)*e

theorem Jet.scaled (j : Jet n G δ a b c u v w) (k : ℤ) :
    (k*a)^3+(k*b)^3+(k*c)^3=δ^3*(n*k^3) := by
  linear_combination k^3*j.source

structure Frame (c a G B D r v K : ℤ) : Prop where
  cube : a=c^3
  level : G=1+128*a^2
  plus : B+D=G
  minus : B-D=r^2
  root : D=8*a*v
  mult : K=7*B^3+2*v*(3*B^2-(G+1)*D^2)

variable {B D r K : ℤ}

def X (a B D : ℤ) := B-16*a*D
def Y (a B D : ℤ) := 8*a*B+D
def Z (G r : ℤ) := G*r

theorem Frame.norm (f : Frame c a G B D r v K) :
    Z G r ^ 2 = G*(B^2-D^2) := by
  unfold Z
  rw [mul_pow,← f.minus,show G*(B^2-D^2)=G*(B+D)*(B-D) by ring, f.plus]
  ring

theorem Frame.sum (f : Frame c a G B D r v K) :
    X a B D+16*a*Y a B D=G*B := by
  rw [f.level,X,Y]
  ring

theorem Frame.square (f : Frame c a G B D r v K) :
    X a B D^2+2*Y a B D^2+2*Z G r^2=3*G*B^2 := by
  rw [f.norm,f.level,X,Y]
  ring

theorem Frame.source (f : Frame c a G B D r v K) :
    4*a*X a B D^3+Y a B D^3+3*Y a B D*Z G r^2=4*a*G*K := by
  rw [f.norm,f.mult,f.level,f.root,X,Y]
  ring

theorem Frame.jet (f : Frame c a G B D r v K) :
    Jet (G*K) (G*B^3) (2*c)
      (2*c*X a B D) (Y a B D+Z G r) (Y a B D-Z G r)
      B (4*c^2*B) (4*c^2*B) := by
  have hc := f.cube
  have hl := f.level
  have hs := f.source
  have hp := f.sum
  rw [hc] at hs hp hl ⊢
  constructor
  · linear_combination 2*hs
  · linear_combination -B^3*hl
  · linear_combination 2*c*B^2*hp
  · have hq := f.square
    rw [hc] at hq
    linear_combination 4*c^2*B*hq

theorem Frame.combo (f : Frame c a G B D r v K) :
    4*a*K-2*(14*a-1)*B^3=G*(2*B^2+B*D-D^2-D^3) := by
  rw [f.mult,← f.plus,f.root]
  ring

theorem Frame.pair (f : Frame c a G B D r v K) :
    B=1+2*c*(4*c^2*(16*a-v)) := by
  linear_combination f.plus + f.level - f.root + 8*(16*a-v)*f.cube

#print axioms Jet.transfer
#print axioms Frame.jet
#print axioms Frame.combo
#print axioms Frame.pair

end ThreeCubesResearch.ID.Translate
