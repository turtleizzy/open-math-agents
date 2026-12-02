import PrimeQuadraticContent
import CubeDescentFamily
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! A prime-leading residual test on the original integer lattice works
at arbitrary common denominator. The given point is O+V/d, so integer
parameters give integer triples without any divisibility hypotheses. -/
namespace ThreeCubesResearch.FixedDenominatorPrimeDirection
open CubeDescentFamily SumOfThreeCubes

def point (O V : Vector) (s : ℤ) : Vector := fun i => O i+s*V i
def old (d : ℤ) (O V : Vector) : Vector := fun i => d*O i+V i
def constant (n : ℤ) (O : Vector) := n-total O
def middle (n d : ℤ) (O V : Vector) := d*constant n O-3*polar O V
def leading (n d : ℤ) (O V : Vector) := d*middle n d O V-3*polar V O

theorem leading_eq (n d : ℤ) (O V : Vector) (source : total (old d O V)=n*d^3) :
    d*leading n d O V=total V := by
  unfold leading middle constant total old polar at *
  linear_combination -source

theorem factorization (n d : ℤ) (O V : Vector) (source : total (old d O V)=n*d^3) (s : ℤ) :
    total (point O V s)-n=(d*s-1)*(leading n d O V*s^2+middle n d O V*s+constant n O) := by
  have h := leading_eq n d O V source
  unfold leading middle constant total point polar at *
  linear_combination -s^3*h

theorem represents (n d : ℤ) (O V : Vector) (source : total (old d O V)=n*d^3)
    {g q S : ℤ} (gn : g≠0) (qp : Prime q) (level : leading n d O V=g*q)
    (gm : g∣middle n d O V) (gc : g∣constant n O)
    (square : S^2=(middle n d O V)^2-4*leading n d O V*constant n O) : IsSumOfThreeCubes n := by
  rw [level] at square
  obtain ⟨s,root⟩ := PrimeQuadraticContent.integer_root g q _ _ S gn qp gm gc square
  have e := factorization n d O V source s
  rw [level,root,mul_zero,sub_eq_zero] at e
  exact ⟨point O V s 0,point O V s 1,point O V s 2,e.symm⟩

theorem old_polars (n d : ℤ) (O V : Vector) (source : total (old d O V)=n*d^3) :
    d^2*middle n d O V=3*polar V (old d O V)-2*total V ∧
    d^3*constant n O=total V-3*polar V (old d O V)+3*polar (old d O V) V := by
  unfold middle constant total old polar at *
  constructor <;> linear_combination -source

theorem discriminant (n d : ℤ) (O V : Vector) (source : total (old d O V)=n*d^3) :
    d^4*((middle n d O V)^2-4*leading n d O V*constant n O)=
      9*(polar V (old d O V))^2-12*polar (old d O V) V*total V := by
  obtain ⟨m,k⟩ := old_polars n d O V source
  have l := leading_eq n d O V source
  calc _ = (d^2*middle n d O V)^2-4*(d*leading n d O V)*(d^3*constant n O) := by ring
       _ = _ := by rw [m,l,k];ring

def from_offset (d : ℤ) (P W : Vector) := point P W d
def base (W : Vector) : Vector := fun i => -W i

theorem offset_source (d : ℤ) (P W : Vector) : old d (base W) (from_offset d P W)=P := by
  funext i
  unfold old base from_offset point
  ring

theorem offset_leading (n d : ℤ) (P W : Vector) :
    leading n d (base W) (from_offset d P W)=
      d^2*(n+total W)+3*polar P W+3*d*polar W P := by
  unfold leading middle constant total base from_offset point polar
  ring

theorem old_prime {p d n : ℤ} {P W : Vector} (pd : p∣d) :
    p∣leading n d (base W) (from_offset d P W)-3*polar P W := by
  obtain ⟨k,hk⟩ := pd
  refine ⟨p*k^2*(n+total W)+3*k*polar W P,?_⟩
  rw [offset_leading,hk]
  ring

theorem old_three (n k : ℤ) (P W : Vector) :
    leading n (3*k) (base W) (from_offset (3*k) P W)=
      3*(3*k^2*(n+total W)+polar P W+3*k*polar W P) := by
  rw [offset_leading]
  ring

#print axioms factorization
#print axioms represents
#print axioms old_polars
#print axioms discriminant
#print axioms old_prime
#print axioms old_three
end ThreeCubesResearch.FixedDenominatorPrimeDirection
