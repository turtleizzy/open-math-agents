import Dec28SampleExpand

/-! The even and odd subsystems together exclude every quadratic relation. -/
namespace ThreeCubesResearch.SampleHeight

open Matrix CubicBalance.SkewAlgebra

variable {x : ℚ} {c l q : Q}

theorem Regular.even (r : Regular x) (h : coeffs x c l q=0) :
    c 0=0 ∧ c 1=0 ∧ q 0=0 ∧ q 1=0 ∧ l 2=0 := by
  have i : c 1= -omega x*c 0 := by
    apply mul_left_cancel₀ r.e0
    have e : G₀ x*c 0+E₀ x*c 1=0 := congrFun h 0
    unfold G₀ E₀ at *
    linear_combination e
  have j : q 1= -(a x)^3*q 0 := by
    apply mul_left_cancel₀ r.e3
    have e : G₃ x*q 0+E₃ x*q 1=0 := congrFun h 8
    unfold G₃ E₃ at *
    linear_combination e
  have z : low x *ᵥ ![c 0,q 0,l 2]=0 := by
    have a2 := congrFun h 2
    have a4 := congrFun h 4
    have a6 := congrFun h 6
    simp [coeffs,i,j] at a2 a4 a6
    funext k
    fin_cases k <;> simp [low,mulVec,dotProduct,Fin.sum_univ_three]
    · linear_combination a2
    · linear_combination a4
    linear_combination a6
  have e := eq_zero_of_mulVec_eq_zero r.lo z
  have u : c 0=0 := congrFun e 0
  have v : q 0=0 := congrFun e 1
  exact ⟨u,by rw [i,u,mul_zero],v,by rw [j,v,mul_zero],congrFun e 2⟩

theorem Regular.trivial (r : Regular x) (h : coeffs x c l q=0) :
    c=0 ∧ l=0 ∧ q=0 := by
  obtain ⟨a,b,d,e,f⟩ := r.even h
  have z : high x *ᵥ ![l 0,l 1,c 2,q 2]=0 := by
    funext k
    fin_cases k <;> simp [high,mulVec,dotProduct,Fin.sum_univ_succ,← add_assoc]
    · exact congrFun h 1
    · exact congrFun h 3
    · exact congrFun h 5
    exact congrFun h 7
  have v := eq_zero_of_mulVec_eq_zero r.hi z
  have u1 : l 0=0 := congrFun v 0
  have u2 : l 1=0 := congrFun v 1
  have u3 : c 2=0 := congrFun v 2
  have u4 : q 2=0 := congrFun v 3
  refine ⟨?_,?_,?_⟩ <;> funext j <;> fin_cases j <;> assumption

#print axioms Regular.trivial

end ThreeCubesResearch.SampleHeight
