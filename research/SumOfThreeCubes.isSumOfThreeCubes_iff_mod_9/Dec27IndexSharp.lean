import Dec27IndexVertical
import RepeatedCoordinates
import Dec27TwoNormInverse

/-! The degree-three bound for the remaining factor is attained by a
polynomial family with an integral specialization at a non-repeated level. -/
namespace ThreeCubesResearch.CubicIndex
open Polynomial

theorem row_degrees {U Z R P : ℚ[X]} {n : ℚ} (hn : ¬Repeated n)
    (he : 4*(C n-Z^3)-U^3=3*U*R^2*P) :
    3 ∣ U.natDegree ∧ 3 ∣ R.natDegree ∧ 3 ∣ P.natDegree := by
  refine ⟨row_factor hn (Z:=Z) (U:=U) ⟨3*R^2*P,?_⟩,
    row_factor hn (Z:=Z) (U:=U) ⟨3*U*R*P,?_⟩,
    row_factor hn (Z:=Z) (U:=U) ⟨3*U*R^2,?_⟩⟩ <;> rw [he] <;> ring

theorem at_prime {p : ℕ} {n : ℤ} (hp : p.Prime) (hn : (p:ℤ) ∣ n)
    (hn3 : ¬(p:ℤ)^3 ∣ n)
    (ha : ∀ x y : ZMod p, 2*x^3+y^3=0 → x=0 ∧ y=0) :
    ¬Repeated n := by
  rintro ⟨x,y,h⟩
  obtain ⟨a,b,c,m,hm,hx,hy,_⟩ := TwoNorm.clear x y 0
  apply RepeatedCoordinates.exclude hp hn hn3 ha (a:=a) (b:=b) hm
  have hh : 2*(a:ℚ)^3+(b:ℚ)^3=(n:ℚ)*(m:ℚ)^3 := by
    rw [←hx,←hy,←h]
    ring
  exact_mod_cast hh

namespace Sharp

noncomputable section
def r : ℚ[X] := 3*X-1
def U : ℚ[X] := -7-12*r^3
def Z : ℚ[X] := r*(U-12)
def R : ℚ[X] := U-18
def P : ℚ[X] := 1-12*X+36*X^2-36*X^3

theorem no_pair : ¬Repeated 1008 := by
  simpa using at_prime (p:=7) (n:=1008) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem polynomial : 4*(C 1008-Z^3)-U^3=3*U*R^2*P := by
  unfold P R Z U r
  rw [map_ofNat]
  ring

theorem degrees : U.natDegree=3 ∧ Z.natDegree=4 ∧ R.natDegree=3 ∧ P.natDegree=3 := by
  unfold P R Z U r
  refine ⟨?_,?_,?_,?_⟩ <;> compute_degree!

theorem specialize : U.eval 0=5 ∧ Z.eval 0=7 ∧ R.eval 0= -13 ∧ P.eval 0=1 ∧
    (-4:ℤ)^3+9^3+7^3=1008 := by
  norm_num [P,R,Z,U,r]

#print axioms no_pair
#print axioms polynomial
#print axioms degrees
#print axioms specialize

end
end Sharp
end ThreeCubesResearch.CubicIndex
