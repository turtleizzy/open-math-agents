import Dec27NormSquareTest

/-! Write the cubic-algebra element as (a+bθ)/(c+dθ). The resulting two
equations are linear in the prospective pair sum and third coordinate. -/

namespace ThreeCubesResearch.NormSquare.Mob
open SumOfThreeCubes

section
variable {R : Type*} [CommRing R]

def det (a b c d : R) := b*c-a*d
def f (a c : R) := a^3-6*a^2*c-4*c^3
def g (S z a c : R) := (5*S+3*z)*a^3+3*S*a*c^2+(S-3*z)*c^3
def mark (S z a c : R) := (a-c)*S+3*c*z
def delta (n S z a b c d : R) := n*(2*b^2+d^2)-a*mark S z a c

structure Frame (n S z a b c d : R) : Prop where
  left : f a c+n*f b d=3*det a b c d*mark S z a c
  right : g S z a c+n*g S z b d+3*n*(b+2*d)*det a b c d=0

variable {n S z a b c d : R}

structure Parts (n a b c d m N T A j : R) : Prop where
  hm : m=a^3+n*b^3
  hN : N=c^3+n*d^3
  hT : T=a*c^2+n*b*d^2
  hA : A=a^2*c+n*b^2*d
  hj : j=det a b c d

variable {m N T A j : R}

theorem Parts.lines (P : Parts n a b c d m N T A j) (H : Frame n S z a b c d) :
    m-6*A-4*N=3*j*((a+2*c)*S-3*c*(S-z)) ∧
    (8*m+3*T-2*N)*S-3*(m-N)*(S-z) = -3*n*(b+2*d)*j ∧
    3*c*(T+2*m)+a*(N-m)=3*j*delta n S z a b c d := by
  rw [P.hm,P.hN,P.hT,P.hA,P.hj]
  obtain ⟨hl,hr⟩ := H
  unfold f mark at hl
  unfold g at hr
  unfold delta mark det
  unfold det at hl hr
  refine ⟨?_,?_,?_⟩
  · linear_combination hl
  · linear_combination hr
  · linear_combination -a*hl

def v9 (m N T A : R) :=
  (3*(A+2*T)-8*(N-m))^2+36*(N-m)*(3*T-2*(N-m))
def s3 (m N T A W : R) :=
  -6*A*(N-m)-18*A*N-9*W+18*T^2-(N-m)^2-3*(N-m)*N

theorem Parts.expand (P : Parts n a b c d m N T A j) :
    v9 m N T A = -(m-6*A-4*N)*(8*m+3*T-2*N)-9*n*(a+2*c)*(b+2*d)*j^2 ∧
    s3 m N T A (n*b*c*j^2) = -(m-6*A-4*N)*(m-N)-9*n*c*(b+2*d)*j^2 := by
  rw [P.hm,P.hN,P.hT,P.hA,P.hj]
  unfold v9 s3 det
  constructor <;> ring

theorem Parts.values (P : Parts n a b c d m N T A j) (H : Frame n S z a b c d) :
    v9 m N T A = 27*j^2*delta n S z a b c d*(S-z) ∧
    s3 m N T A (n*b*c*j^2) = 9*j^2*delta n S z a b c d*S := by
  obtain ⟨hl,hr,hd⟩ := P.lines H
  rw [P.expand.1,P.expand.2,hl]
  constructor
  · linear_combination -3*j*(a+2*c)*hr+9*j*(S-z)*hd
  · linear_combination -3*j*c*hr+3*j*S*hd

end

variable {n S z a b c d m N T A j : ℚ}

theorem Parts.coefficients (P : Parts n a b c d m N T A j) (h : N ≠ 0) :
    Coeff n (T/N) (c*j/N) (-d*j/N) (A/N) (-a*j/N) (b*j/N) (m/N)
      (n*b*c*j^2/N^2) := by
  have es := P.hN
  rw [P.hm,P.hT,P.hA,P.hj]
  unfold det
  constructor <;> field_simp <;> rw [es] <;> ring

end ThreeCubesResearch.NormSquare.Mob
