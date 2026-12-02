import FixedDenominatorPrimeDirection
import IntegralSecant

/-! An arbitrary reduced old parameter e/d. This allows all integer
points of a line to be retained when its direction is primitive. -/
namespace ThreeCubesResearch.PrimitiveLinePrimeDirection
open CubeDescentFamily FixedDenominatorPrimeDirection SumOfThreeCubes

def source (d e : ℤ) (O V : Vector) : Vector := fun i => d*O i+e*V i

structure Residual (n d e : ℤ) (O V : Vector) (L M N : ℤ) : Prop where
  cub : total V=d*L
  quad : 3*polar V O+e*L=d*M
  lin : 3*polar O V+e*M=d*N
  con : n-total O=e*N

theorem exists_residual (n d e : ℤ) (O V : Vector) (cop : IsCoprime d e) (dn : d≠0)
    (on : total (source d e O V)=n*d^3) : ∃L M N : ℤ, Residual n d e O V L M N := by
  have ex : total V*e^3+3*polar V O*e^2*d+3*polar O V*e*d^2+(total O-n)*d^3=0 := by
    dsimp [source,total,polar] at on ⊢
    linear_combination on
  obtain ⟨L,M,N,hL,hM,hN,hc⟩ := IntegralSecant.peel_cubic dn cop ex
  exact ⟨L,M,N,⟨hL,by linear_combination hM,by linear_combination hN,by linear_combination -hc⟩⟩

theorem factor {n d e L M N : ℤ} {O V : Vector} (r : Residual n d e O V L M N) (s : ℤ) :
    total (point O V s)-n=(d*s-e)*(L*s^2+M*s+N) := by
  obtain ⟨hc,hq,hl,hn⟩ := r
  dsimp [point,total,polar] at *
  linear_combination s^3*hc+s^2*hq+s*hl-hn

theorem integral {n d e L M N : ℤ} {O V : Vector} (r : Residual n d e O V L M N)
    {g q S : ℤ} (gn : g≠0) (qp : Prime q) (lead : L=g*q) (gm : g∣M) (gN : g∣N)
    (square : S^2=M^2-4*L*N) : ∃s : ℤ,total (point O V s)=n := by
  subst L
  obtain ⟨s,h⟩ := PrimeQuadraticContent.integer_root g q M N S gn qp gm gN square
  have eq := factor r s
  rw [h,mul_zero,sub_eq_zero] at eq
  exact ⟨s,eq⟩

theorem integral_origin {n d e : ℤ} {P Q : Vector} {a b : ℤ}
    (bez : a*d+b*e=1) (x : total P=n*d^3) (y : total Q=n*e^3) :
    let O : Vector := fun i => a*P i+b*Q i
    let V : Vector := fun i => e*P i-d*Q i
    source d b O V=P ∧ source e (-a) O V=Q ∧
      total (source d b O V)=n*d^3 ∧ total (source e (-a) O V)=n*e^3 := by
  dsimp only
  have hp : source d b (fun i => a*P i+b*Q i) (fun i => e*P i-d*Q i)=P := by
    funext i
    dsimp [source]
    linear_combination P i*bez
  have hq : source e (-a) (fun i => a*P i+b*Q i) (fun i => e*P i-d*Q i)=Q := by
    funext i
    dsimp [source]
    linear_combination Q i*bez
  exact ⟨hp,hq,by rw [hp];exact x,by rw [hq];exact y⟩

#print axioms exists_residual
#print axioms integral
#print axioms integral_origin
end ThreeCubesResearch.PrimitiveLinePrimeDirection
