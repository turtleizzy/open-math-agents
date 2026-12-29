import Dec29CubeNormScreen

/-! An off-diagonal pair suffices at every noncube level. Both remaining variables have bounded norms. -/
namespace ThreeCubesResearch.CubeNorm

open EisensteinResidual QuadraticAlgebra

def slot (n u v k : ℤ) := (n-(u^3+v^3-3*u^2*v)-3*k)/(3*(u-v))

structure Row (n u v k : ℤ) (e : Eis) : Prop where
  diff : u≠v
  ne : k≠0
  first : 9*k∣(carrier n u v).norm
  exactBase : base u v (slot n u v k) k=n
  second : k^2*e.norm∣(edge u v (slot n u v k) k).norm
  test : Split k (edge u v (slot n u v k) k) e

variable {n u v w k x y z : ℤ} {e : Eis}

theorem slot_eq (j : u≠v) (b : base u v w k=n) : slot n u v k=w := by
  unfold slot
  apply Int.ediv_eq_of_eq_mul_left (mul_ne_zero (by decide) (sub_ne_zero.mpr j))
  rw [←b,base]
  ring

theorem accept (j : u≠v) (nz : k≠0) (b : base u v w k=n)
    (s : Split k (edge u v w k) e) : Row n u v k e := by
  have d := passes nz b s
  refine ⟨j,nz,d.1,?_,?_,?_⟩ <;> rw [slot_eq j b]
  · exact b
  · exact d.2
  · exact s

theorem Row.sound (t : Row n u v k e) : SumOfThreeCubes.IsSumOfThreeCubes n :=
  Test.read ⟨u,v,_,k,t.ne,t.exactBase,e,t.test⟩

theorem separate (nc : Noncube n) (b : n=x^3+y^3+z^3) (j : x+y≠z) :
    ∃ u v k e, Row n u v k e := by
  have q : z^2-z*y+y^2≠0 := by
    intro h
    have a : z=0 := by nlinarith [sq_nonneg (z-y)]
    have d : y=0 := by nlinarith [sq_nonneg (z-y)]
    exact nc x (by rw [b,a,d];ring)
  have p : x+y≠0 := by
    intro h
    exact nc z (by rw [b,show x= -y by omega];ring)
  have h : content x y z≠0 := mul_ne_zero p q
  exact ⟨_,_,_,_,accept j h ((param_base x y z).trans b.symm) (param_split x y z h)⟩

theorem rows_iff (nc : Noncube n) :
    SumOfThreeCubes.IsSumOfThreeCubes n ↔ ∃ u v k e, Row n u v k e := by
  constructor
  · rintro ⟨x,y,z,b⟩
    by_cases t : x+y=z
    · by_cases l : y+z=x
      · have j : z+x≠y := by
          intro e
          exact nc 0 (by rw [b,show x=0 by omega,show y=0 by omega,show z=0 by omega];ring)
        exact separate nc (by rw [b];ring) j
      exact separate nc (by rw [b];ring) l
    exact separate nc b t
  rintro ⟨u,v,k,e,h⟩
  exact h.sound

theorem Row.bounds (nc : Noncube n) (t : Row n u v k e) :
    |9*k|≤(carrier n u v).norm ∧ k^2*e.norm≤(edge u v (slot n u v k) k).norm :=
  box nc t.ne t.exactBase t.test

#print axioms slot_eq
#print axioms rows_iff
#print axioms Row.bounds

end ThreeCubesResearch.CubeNorm
