import Dec29ICNDyadicWall

/-! Removing a possible quadratic error by an Artin–Schreier translation. -/
namespace ThreeCubesResearch.ICN.Dyadic
open Polynomial

private theorem t : (2:P)=0 := by simpa using CharP.cast_eq_zero P 2

private theorem fix (d:K) : (C d:P)^2=C d := by
  rw [←map_pow,(show ∀ i:K, i^2=i by decide +kernel) d]

theorem shift_regular {r q:P} {a c d:K}
    (h : r^2+r+q^3=C a+C c*X+C d*X^2) :
    (r+C d*X).natDegree=0 ∧ q.natDegree=0 ∧ c=d := by
  have e : (r+C d*X)^2+(r+C d*X)+q^3=C a+C (c+d)*X := by
    rw [add_pow_expChar,mul_pow,fix,map_add]
    linear_combination h+C d*X^2*t
  obtain ⟨i,j,k⟩:=good _ _ _ _ e
  exact ⟨i,j,sub_eq_zero.mp (by rw [CharTwo.sub_eq_add,k])⟩

theorem shift_wall {r q:P} {a b c d:K}
    (h : X*(r^2+r+q^3+C a+C c*X+C d*X^2)+r+C b=0)
    (rd : r.natDegree≤5) :
    (r+C d*X).natDegree=0 ∧ q.natDegree=0 ∧ c=d := by
  have e : X*((r+C d*X)^2+(r+C d*X)+q^3+C (a+d)+C (c+d)*X)+(r+C d*X)+C b=0 := by
    rw [add_pow_expChar,mul_pow,fix,map_add,map_add]
    linear_combination h+(C d*X+C d*X^2)*t
  let R:=r+C d*X
  have w : R.natDegree≤5 := natDegree_add_le_of_degree_le rd (by
    have v:=natDegree_C_mul_le d X
    rw [natDegree_X] at v
    omega)
  have f : X*q^3= -(X*(R^2+R+C (a+d)+C (c+d)*X)+R+C b) := by
    dsimp [R]
    linear_combination e
  have qd : q.natDegree≤3 := by
    by_cases qn : q=0
    · simp [qn]
    have v:=congrArg natDegree f
    rw [natDegree_X_mul (pow_ne_zero _ qn),natDegree_pow,natDegree_neg] at v
    have z1:=natDegree_add_le (X*(R^2+R+C (a+d)+C (c+d)*X)+R) (C b)
    have z2:=natDegree_add_le (X*(R^2+R+C (a+d)+C (c+d)*X)) R
    have z3:=natDegree_mul_le (p:=X) (q:=R^2+R+C (a+d)+C (c+d)*X)
    have z4:=natDegree_add_le (R^2+R+C (a+d)) (C (c+d)*X)
    have z5:=natDegree_add_le (R^2+R) (C (a+d))
    have z6:=natDegree_add_le (R^2) R
    have z7:=natDegree_C_mul_le (c+d) X
    rw [natDegree_C] at z1 z5
    rw [natDegree_X] at z3 z7
    rw [natDegree_pow] at z6
    omega
  obtain ⟨i,j,k⟩:=face_small e w qd
  exact ⟨i,j,sub_eq_zero.mp (by rw [CharTwo.sub_eq_add,k])⟩

#print axioms shift_regular
#print axioms shift_wall
end ThreeCubesResearch.ICN.Dyadic
