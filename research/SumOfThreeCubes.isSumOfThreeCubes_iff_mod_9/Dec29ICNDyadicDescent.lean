import Dec29ICNDyadicAS

/-! Repeated Artin–Schreier contraction in characteristic two. -/
namespace ThreeCubesResearch.ICN.Dyadic
open Polynomial

private theorem t : (2:P)=0 := by simpa using CharP.cast_eq_zero P 2
private theorem sd (p:P) : derivative (p^2)=0 := by
  rw [derivative_pow,CharP.cast_eq_zero K 2];simp

theorem low {u y l : P} {c : K} (dl : l.natDegree=1) (dd : derivative l=1)
    (du : u.natDegree≠0) (h : (l+1)*(y^2+y)= l*(u^3+C c)) :
    u+l*(l+1)*derivative u=0 ∧ C c=0 := by
  have a : (l+1).natDegree=1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt,dl]
    rw [dl,natDegree_one];omega
  have de := eq_degrees dl du h
  have diff := formula dd h
  have js : u+l*(l+1)*derivative u=0 := by
    by_contra jn
    have un : u≠0 := fun e => du (by rw [e,natDegree_zero])
    have q := congrArg natDegree diff
    rw [natDegree_mul (pow_ne_zero _ un) jn,natDegree_pow] at q
    have b := natDegree_add_le ((l+1)^2*derivative y) (C c)
    have w := natDegree_mul_le (p:=(l+1)^2) (q:=derivative y)
    have z := natDegree_derivative_lt (show y.natDegree≠0 by omega)
    rw [natDegree_C] at b
    rw [natDegree_pow,a] at w
    exact small dl (by omega) h (const_one (by omega) jn)
  refine ⟨js,?_⟩
  by_contra cn
  rw [js,mul_zero] at diff
  have dv : l+1 ∣ C c := by
    refine ⟨-((l+1)*derivative y),?_⟩
    linear_combination -diff
  have := natDegree_le_of_dvd dv cn
  rw [natDegree_C,a] at this
  omega

theorem down {u y l : P} {c : K} (dl : l.natDegree=1) (dd : derivative l=1)
    (du : u.natDegree≠0) (h : (l+1)*(y^2+y)= l*(u^3+C c)) :
    ∃ v z : P, v.natDegree≠0 ∧ v.natDegree<u.natDegree ∧
        (l+1+1)*(z^2+z)=(l+1)*(v^3+C c) := by
  obtain ⟨js,cs⟩ := low dl dd du h
  have ln : l≠0 := by intro e;rw [e,natDegree_zero] at dl;omega
  have a : (l+1).natDegree=1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt,dl]
    rw [dl,natDegree_one];omega
  have an : l+1≠0 := by intro e;rw [e,natDegree_zero] at a;omega
  have j := congrArg (fun z:P => derivative z) js
  simp only [map_add,derivative_mul,dd,derivative_one,map_zero,add_zero,mul_one,one_mul] at j
  have d2 : derivative (derivative u)=0 := by
    apply mul_left_cancel₀ (mul_ne_zero ln an)
    linear_combination j-(l+1)*derivative u*t
  obtain ⟨e,de⟩ := square d2
  have us : u=l*(l+1)*e^2 := by
    rw [de] at js
    linear_combination js-l*(l+1)*e^2*t
  have en : e≠0 := by
    intro ez
    rw [us,ez] at du
    simp at du
  have dg := congrArg natDegree us
  rw [natDegree_mul (mul_ne_zero ln an) (pow_ne_zero _ en),natDegree_mul ln an,
      natDegree_pow,dl,a] at dg
  let v:=l*e
  let w:=l^2*(l+1)*e^3
  have vd : v.natDegree=1+e.natDegree := by rw [show v=l*e from rfl,natDegree_mul ln en,dl]
  refine ⟨v,y+w,by omega,by omega,?_⟩
  have eq : y^2+y=w^2 := by
    apply mul_left_cancel₀ an
    dsimp [w]
    rw [us,cs] at h
    linear_combination h
  have ne : (y+w)^2+(y+w)=w := by linear_combination eq+(y*w+w^2)*t
  rw [ne,cs,add_zero]
  dsimp [w,v]
  linear_combination l^2*(l+1)*e^3*t

theorem obstruction (u y l : P) (c : K) (dl : l.natDegree=1) (dd : derivative l=1)
    (h : (l+1)*(y^2+y)= l*(u^3+C c)) : u.natDegree=0 := by
  by_contra du
  obtain ⟨v,z,vn,ds,hz⟩ := down dl dd du h
  have a : (l+1).natDegree=1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt,dl]
    rw [dl,natDegree_one];omega
  exact vn (obstruction v z (l+1) c a (by rw [map_add,dd,derivative_one,add_zero]) hz)
termination_by u.natDegree

#print axioms low
#print axioms down
#print axioms obstruction
end ThreeCubesResearch.ICN.Dyadic
