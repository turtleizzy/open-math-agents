import Dec30LadderPrimitive

/-! The graph has degree at most one when primitive inputs outrun the square root of the output height. -/
namespace ThreeCubesResearch.Ladder

open Polynomial

variable {P Q : ℚ[X]}

theorem graph_height (h : IsCoprime P Q) (z : 2≤ P.natDegree ∨ 1≤ Q.natDegree) :
    ∃ K : ℤ, 0≤ K ∧ ∀ d : Sample, d.x≠0 → d.g≠0 → IsCoprime d.x d.y →
      Fits P Q d → height d^2≤ K*sizeOut d := by
  obtain ⟨l,A,B,U,V,e,f,a,b,c,r⟩ := two_forms h z
  obtain ⟨M,S,m,s,w⟩ := bound_value a b
  obtain ⟨N,T,n,t,u⟩ := bound_value c r
  refine ⟨S*N+T*M,by positivity,fun d p g gc hd => ?_⟩
  obtain ⟨i,hi,li⟩ := w d p
  obtain ⟨j,hj,lj⟩ := u d p
  obtain ⟨nz,k⟩ := powers p g hd e f m n hi hj
  have hn := height_nn d
  have sn := sizeOut_nn d
  apply primitive_lower p gc nz k
  · rw [abs_mul,abs_of_pos n]
    apply (mul_le_mul_of_nonneg_right li n.le).trans
    rw [show S*sizeOut d*height d^l*N=S*N*sizeOut d*height d^l by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) sn) (by positivity)
  · rw [abs_mul,abs_of_pos m]
    apply (mul_le_mul_of_nonneg_right lj m.le).trans
    rw [show T*sizeOut d*height d^l*M=T*M*sizeOut d*height d^l by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) sn) (by positivity)

theorem low_degree (h : IsCoprime P Q)
    (f : ∀ K : ℤ, 0≤ K → ∃ d : Sample, d.x≠0 ∧ d.g≠0 ∧ IsCoprime d.x d.y ∧
      Fits P Q d ∧ K*sizeOut d< height d^2) :
    P.natDegree≤1 ∧ Q.natDegree=0 := by
  by_contra bad
  obtain ⟨K,p,u⟩ := graph_height h (by omega)
  obtain ⟨d,a,b,c,r,v⟩ := f K p
  exact v.not_ge (u d a b c r)

#print axioms graph_height
#print axioms low_degree

end ThreeCubesResearch.Ladder
