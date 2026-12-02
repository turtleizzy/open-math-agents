import PrimitiveLinePrimeDirection
import RichmondPrimeSquareCriterion

/-! Permitting any unit numerator for the old rational parameter makes
the local direction requirements projective and allows a homogeneous
binary cubic prime-values input. -/
namespace ThreeCubesResearch.ProjectivePrimeDirections
open CubeDescentFamily PrimitiveLinePrimeDirection RichmondPrimeSquareCriterion SumOfThreeCubes

theorem unscale {m u : ℤ} {V β : Vector} (cop : IsCoprime m u)
    (near : ∀i,m∣V i-u*β i) : ∃ e : ℤ,IsCoprime m e ∧ ∀i,m∣e*V i-β i := by
  obtain ⟨a,b,bez⟩ := cop
  refine ⟨b,⟨a,u,by linear_combination bez⟩,?_⟩
  intro i
  obtain ⟨k,h⟩ := near i
  exact ⟨b*k-a*β i,by linear_combination b*h+β i*bez⟩

theorem origin {m d e : ℤ} {P V : Vector} (dm : d∣m) (cop : IsCoprime m e)
    (near : ∀i,m∣P i-e*V i) : ∃ O : Vector,IsCoprime d e ∧ source d e O V=P := by
  choose O hO using fun i => dm.trans (near i)
  refine ⟨O,cop.of_isCoprime_of_dvd_left dm,?_⟩
  funext i
  dsimp [source]
  linear_combination -(hO i)

theorem old_discriminant {n d e L M N : ℤ} {O V : Vector} (r : Residual n d e O V L M N) :
    d^4*(M^2-4*L*N)=9*(polar V (source d e O V))^2-12*polar (source d e O V) V*total V := by
  obtain ⟨lc,mc,nc,_⟩ := r
  have m : d^2*M=3*polar V (source d e O V)-2*e*total V := by
    dsimp [polar,source,total] at *
    linear_combination -d*mc-e*lc
  have k : d^3*N=3*polar (source d e O V) V-3*e*polar V (source d e O V)+e^2*total V := by
    dsimp [polar,source,total] at *
    linear_combination -d^2*nc-e*d*mc-e^2*lc
  calc _ = (d^2*M)^2-4*(d*L)*(d^3*N) := by ring
       _ = _ := by rw [m,k,←lc];ring

def binary (D k g b u z : ℤ) :=
  g*u^3+3*b^2*k*u^2*z+3*b*D*k^2*u*z^2+D^2*k^3*z^3

theorem chart (D k g a b c u z : ℤ) (base : a^3+b^3+c^3=D*g) :
    (a*u)^3+(b*u+D*k*z)^3+(c*u)^3=D*binary D k g b u z := by
  dsimp [binary]
  linear_combination u^3*base

def split (n : ℤ) : Prop := ∃ (O V : Vector) (e q M N S : ℤ),
    IsCoprime (3*D n) e ∧ PrimitiveDirection V ∧ source (3*D n) e O V=P n ∧
    Residual n (3*D n) e O V (3*q) (3*M) (3*N) ∧ Prime q ∧ S^2=M^2-4*q*N

theorem represents {n : ℤ} (h : split n) : IsSumOfThreeCubes n := by
  obtain ⟨O,V,e,q,M,N,S,_,_,_,r,hq,hs⟩ := h
  obtain ⟨s,sol⟩ := PrimitiveLinePrimeDirection.integral r (g:=3) (q:=q) (S:=3*S)
    (by decide) hq rfl (dvd_mul_right _ _) (dvd_mul_right _ _) (by linear_combination 9*hs)
  let R := FixedDenominatorPrimeDirection.point O V s
  exact ⟨R 0,R 1,R 2,sol.symm⟩

theorem reduces (h : ∀ n : ℤ,¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) →
    (¬∃b : ℤ,n=b^3) → split n) : type_of% @SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9 := by
  intro n
  refine ⟨mod_9_of_isSumOfThreeCubes n,?_⟩
  intro hn
  by_cases cube : ∃b : ℤ,n=b^3
  · obtain ⟨b,rfl⟩ := cube
    exact ⟨b,0,0,by ring⟩
  · exact represents (h n hn cube)

#print axioms unscale
#print axioms old_discriminant
#print axioms reduces
end ThreeCubesResearch.ProjectivePrimeDirections
