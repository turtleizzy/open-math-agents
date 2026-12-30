import Dec29FXUnitaryOrbit

/-! At a prime with b a norm-one element, a conjugator on the marked
space has determinant in a prescribed norm class. -/

namespace ThreeCubesResearch.FX.Unitary

open NormGrid Matrix

variable {R : Type*} [CommRing R]

theorem cyclic_unique {A D Y : Mat R} {n : R} (a : A*X n=Y*A)
    (d : D*X n=Y*D) (last : ∀ i, A i 2=D i 2) : A=D := by
  have first (i : Fin 3) : A i 0=D i 0 := by
    have u := congrArg (fun U : Mat R => U i 2) a
    have v := congrArg (fun U : Mat R => U i 2) d
    simp [X,mul_apply,Fin.sum_univ_three,last] at u v
    exact u.trans v.symm
  have second (i : Fin 3) : A i 1=D i 1 := by
    have u := congrArg (fun U : Mat R => U i 0) a
    have v := congrArg (fun U : Mat R => U i 0) d
    simp [X,mul_apply,Fin.sum_univ_three,first] at u v
    exact u.trans v.symm
  ext i j
  fin_cases j
  · exact first i
  · exact second i
  · exact last i

theorem norm_class {w z x n b B e : R} {A : Mat R}
    (s : w+z+1=0) (p : w*z=1) (q : b*B=1) (eq : x^3+e*b*B=n)
    (a : A*X n=M w z x b B e*A) :
    ∃ y, A=P w z x b B*C n y ∧ A.det=B*N n y := by
  let v := A 1 2
  let u := b*A 0 2+w*x*v
  let r := A 2 2-z*x*u-w*x^2*v
  let y : Vec R := ⟨r,u,v⟩
  have hy : A=P w z x b B*C n y := by
    apply cyclic_unique a (clear_conj s p eq y)
    intro i
    fin_cases i <;> simp [P,C,y,r,u,v,mul_apply,Fin.sum_univ_three]
    · linear_combination -(A 0 2)*q
    · linear_combination -(A 1 2)*q
  refine ⟨y,hy,?_⟩
  rw [hy,det_mul,det_P,det_C]
  linear_combination B * N n y * q

theorem residual_class {w z x b B e : R} {A : Mat R}
    (s : w+z+1=0) (p : w*z=1) (q : b*B=1) (eq : x^3+e*b*B=0)
    (a : A*X 0=M w z x b B e*A) :
    ∃ r : R, A.det=B*r^3 := by
  obtain ⟨y,_,d⟩ := norm_class s p q eq a
  exact ⟨y.r,by simpa [N] using d⟩

#print axioms cyclic_unique
#print axioms norm_class
#print axioms residual_class

end ThreeCubesResearch.FX.Unitary
