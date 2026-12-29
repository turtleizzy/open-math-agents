import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Cofactors in the grid. A triple A,B,C of rows below denotes the matrix
  [ A₀  B₂  C₁ ]
  [ C₂  A₁  B₀ ]
  [ B₁  C₀  A₂ ].
The even permutation products are row products and the odd ones are
componentwise products. No inverses are required for the identities.
-/

namespace ThreeCubesResearch.FX.Grid

structure Row (R : Type*) where
  x : R
  y : R
  z : R

section
variable {R : Type*} [CommRing R]

def tri (A : Row R) := A.x*A.y*A.z
def dot (A B : Row R) := A.x*B.x+A.y*B.y+A.z*B.z
def sum (A : Row R) := A.x+A.y+A.z
def pairs (A : Row R) := A.x*A.y + A.y*A.z + A.z*A.x
def scale (r : R) (A : Row R) : Row R := ⟨r*A.x,r*A.y,r*A.z⟩

def oddTerms (A B C : Row R) : Row R := ⟨A.x*B.x*C.x,A.y*B.y*C.y,A.z*B.z*C.z⟩
def evenTerms (A B C : Row R) : Row R := ⟨tri A,tri B,tri C⟩
def det (A B C : Row R) := sum (evenTerms A B C) - sum (oddTerms A B C)
def shift (A B C : Row R) := pairs (oddTerms A B C) - pairs (evenTerms A B C)
def affine (D J : R) (V : Row R) : Row R := ⟨D*V.x+J,D*V.y+J,D*V.z+J⟩

def cof (A B C : Row R) : Row R :=
  ⟨A.y*A.z-B.x*C.x,A.z*A.x-B.y*C.y,A.x*A.y-B.z*C.z⟩

theorem cofactor_twice (A B C : Row R) :
    cof (cof A B C) (cof B C A) (cof C A B) = scale (det A B C) A := by
  unfold cof scale det evenTerms oddTerms tri sum
  congr 1 <;> ring

theorem all_six (A B C : Row R) :
    evenTerms (cof A B C) (cof B C A) (cof C A B) =
        affine (det A B C) (shift A B C) (evenTerms A B C) ∧
    oddTerms (cof A B C) (cof B C A) (cof C A B) =
        affine (det A B C) (shift A B C) (oddTerms A B C) := by
  unfold affine shift det evenTerms oddTerms cof pairs sum tri
  constructor <;> congr 1 <;> ring

def diagWeight (L M A B C : Row R) :=
  L.x*M.x*A.x*(cof A B C).x + L.y*M.y*A.y*(cof A B C).y +
  L.z*M.z*A.z*(cof A B C).z +
  L.y*M.z*B.x*(cof B C A).x + L.z*M.x*B.y*(cof B C A).y +
  L.x*M.y*B.z*(cof B C A).z +
  L.z*M.y*C.x*(cof C A B).x + L.x*M.z*C.y*(cof C A B).y +
  L.y*M.x*C.z*(cof C A B).z

def pos (w : R) : Row R := ⟨1,w,w^2⟩
def neg (w : R) : Row R := ⟨1,w^2,w⟩

theorem opp_weight (A B C : Row R) {w : R} (hw : w^2+w+1=0) :
    diagWeight (neg w) (pos w) A B C = 3*dot (pos w) (evenTerms A B C) := by
  unfold diagWeight cof pos neg dot evenTerms tri
  dsimp only
  linear_combination
    (2*(w-1)*A.x*A.y*A.z + (w^2-w)*B.x*B.y*B.z
      - (w^2-w+1)*A.x*B.x*C.x - w*A.y*B.y*C.y - w*A.z*B.z*C.z)*hw

theorem same_weight (A B C : Row R) {w : R} (hw : w^2+w+1=0) :
    diagWeight (pos w) (pos w) A B C = -3*dot (neg w) (oddTerms A B C) := by
  unfold diagWeight cof pos neg dot oddTerms
  dsimp only
  linear_combination
    ((w^2-w+1)*A.x*A.y*A.z + w*B.x*B.y*B.z + w*C.x*C.y*C.z
      -2*(w-1)*A.x*B.x*C.x - (w^2-w)*A.z*B.z*C.z)*hw

theorem inverse_weight (A B C : Row R) {w : R} (hw : w^2+w+1=0) :
    diagWeight (neg w) (neg w) A B C = -3*dot (pos w) (oddTerms A B C) := by
  unfold diagWeight cof pos neg dot oddTerms
  dsimp only
  linear_combination
    ((w^2-w+1)*A.x*A.y*A.z + w*B.x*B.y*B.z + w*C.x*C.y*C.z
      -2*(w-1)*A.x*B.x*C.x - (w^2-w)*A.y*B.y*C.y)*hw

theorem dot_affine (V W : Row R) (D J : R) (h : sum V = 0) :
    dot V (affine D J W) = D * dot V W := by
  unfold sum at h
  unfold dot affine
  linear_combination J*h

end

#print axioms cofactor_twice
#print axioms all_six
#print axioms opp_weight
#print axioms same_weight
#print axioms inverse_weight
#print axioms dot_affine

end ThreeCubesResearch.FX.Grid

namespace ThreeCubesResearch.FX.Grid

section
variable {R : Type*} [CommRing R]

def twist (q r : R) (B : Row R) : Row R := ⟨r*B.x,q*B.y,r*B.z⟩

def move (u v : R) (A B C : Row R) : Row R :=
  ⟨u*A.y*A.z-v*B.x*C.x,u*A.z*A.x-v*B.y*C.y,u*A.x*A.y-v*B.z*C.z⟩

theorem twisted_cofactor (q r : R) (A B C : Row R) :
    cof A (twist q r B) (twist r q C) = move 1 (q*r) A B C ∧
    cof (twist q r B) (twist r q C) A = twist r q (move r 1 B C A) ∧
    cof (twist r q C) A (twist q r B) = twist q r (move q 1 C A B) := by
  unfold cof twist move
  refine ⟨?_,?_,?_⟩ <;> congr 1 <;> ring

theorem twisted_terms (q r : R) (A B C : Row R) :
    evenTerms A (twist q r B) (twist r q C) =
      ⟨tri A,q*r*r*tri B,q*r*q*tri C⟩ ∧
    oddTerms A (twist q r B) (twist r q C) = scale (q*r) (oddTerms A B C) := by
  unfold evenTerms oddTerms twist scale tri
  constructor <;> congr 1 <;> ring

def images (w t z a b : R) : Row R :=
  ⟨-z+a*t+b*t^2,-z+a*w*t+b*(w*t)^2,-z+a*w^2*t+b*(w^2*t)^2⟩

theorem images_sum {w : R} (hw : w^2+w+1=0) (t z a b : R) :
    sum (images w t z a b) = -3*z := by
  unfold sum images
  linear_combination (a*t+(w^2-w+1)*b*t^2)*hw

theorem images_second {w : R} (hw : w^2+w+1=0) (t z a b : R) :
    pairs (images w t z a b) = 3*(z^2-t^3*a*b) := by
  have h₃ : w^3=1 := by linear_combination (w-1)*hw
  unfold pairs images
  ring_nf
  simp only [show w^4=w by linear_combination w*h₃,
    show w^5=w^2 by linear_combination w^2*h₃,
    show w^6=1 by linear_combination (w^3+1)*h₃,h₃]
  linear_combination (-2*z*a*t-2*z*b*t^2+a^2*t^2+b^2*t^4+3*a*b*t^3)*hw

theorem images_filters {w : R} (hw : w^2+w+1=0) (t z a b : R) :
    dot (pos w) (images w t z a b) = 3*b*t^2 ∧
    dot (neg w) (images w t z a b) = 3*a*t := by
  unfold dot pos neg images
  constructor
  · linear_combination (-z+(w^2-w+1)*a*t+(w^4-w^3+2*w-2)*b*t^2)*hw
  · linear_combination (-z+2*(w-1)*a*t+(w^3-w+1)*b*t^2)*hw

theorem affine_grid {w : R} (hw : w^2+w+1=0) (x y z t a b : R) :
    let E : Row R := ⟨x+y,x+w*y,x+w^2*y⟩
    let Z := images w t z a b
    sum E - sum Z = 3*(x+z) ∧ pairs Z - pairs E = 3*(z^2-x^2-t^3*a*b) := by
  dsimp only
  rw [images_sum hw,images_second hw]
  unfold sum pairs
  constructor
  · linear_combination y*hw
  · linear_combination -(2*x*y+w*y^2)*hw

end

#print axioms twisted_cofactor
#print axioms twisted_terms
#print axioms images_sum
#print axioms images_second
#print axioms images_filters
#print axioms affine_grid

end ThreeCubesResearch.FX.Grid
