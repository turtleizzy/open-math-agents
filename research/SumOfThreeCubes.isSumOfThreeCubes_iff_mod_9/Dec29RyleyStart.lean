import Dec28EBProject

/-! The same projective point carries a pair of norms over the Eisenstein integers and three pure cubic norms. -/
namespace ThreeCubesResearch.PairedNorm

open CubicPath EisensteinResidual FixedGrid NormGrid QuadraticAlgebra

def a (n r : ℤ) := n^2+3*r^3
def s (n r : ℤ) := 36*n^2*r^3*a n r
def j (n r : ℤ) := 72*n^4*r^3

def P (n r : ℤ) : Point ℤ := ![a n r ^3+j n r-s n r, s n r-j n r,
    s n r-a n r^3, 6*n*r*a n r^2]

def A (n r : ℤ) : Vec ℤ := ⟨a n r,0,0⟩
def B (n r : ℤ) : Vec Eis :=
  ⟨⟨3*r^3,n^2⟩,⟨0,3*n*r⟩,⟨-3*r^2,-6*r^2⟩⟩
def V (n r : ℤ) : Vec ℤ := ⟨-a n r,0,6*r^2⟩
def W (n r : ℤ) : Vec ℤ := ⟨0,6*n*r,0⟩

structure Pure (n : ℤ) (u v w : Vec ℤ) (p : Point ℤ) : Prop where
  prod : mul n u (mul n v w)=⟨p 0+p 1+p 2,-p 3,0⟩
  first : N n u=p 0+p 1
  second : N n v=p 1+p 2
  third : N n w=3*(p 0+p 2)

theorem pure_start (n r : ℤ) : Pure n (A n r) (V n r) (W n r) (P n r) := by
  constructor
  · apply Vec.ext <;> simp [mul,A,V,W,P,s,j,a] <;> ring
  all_goals simp [N,A,V,W,P,s,j,a] <;> ring

theorem real_start (n r : ℤ) : mul n (A n r) (factor n (B n r)) = H (P n r) := by
  apply Vec.ext <;> simp [mul,A,B,factor,pol,norm_eq,H,P,a,s,j] <;> ring_nf
  simp

set_option maxHeartbeats 1100000 in
theorem complex_start (n r : ℤ) : N (n:Eis) (B n r) = C (P n r) := by
  apply QuadraticAlgebra.ext <;>
    simp [N,B,C,P,pow_succ,re_mul,im_mul,s,j,a] <;> ring

theorem start (n r : ℤ) : Project n (A n r) (B n r) (P n r) :=
  ⟨real_start n r,complex_start n r,(pure_start n r).first⟩

theorem start_sound (n r : ℤ) : On n (P n r) := (start n r).sound

#print axioms pure_start
#print axioms start
#print axioms start_sound

end ThreeCubesResearch.PairedNorm
