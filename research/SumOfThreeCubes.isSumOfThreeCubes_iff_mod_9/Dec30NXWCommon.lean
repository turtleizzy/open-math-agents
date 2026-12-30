import Dec30NXWRelative

/-! Primitivity at infinitely many integer inputs forces a common polynomial divisor to be constant. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace RigidCube

variable {A B E G : ℚ[X]}

def Bezout (A B E : ℚ[X]) :=
  {i : ℤ | ∃ a b c : ℤ, (a:ℚ)*A.eval (i:ℚ)+(b:ℚ)*B.eval (i:ℚ)+(c:ℚ)*E.eval (i:ℚ)=1}

theorem factor_bound {x : ℚ} {m M : ℤ} (p : 0<M) (h : x*(m:ℚ)=M) :
    |x|≤(M:ℚ) := by
  have q : 0<(M:ℚ) := by exact_mod_cast p
  have e : m≠0 := by
    intro i
    rw [i,Int.cast_zero,mul_zero] at h
    exact q.ne h
  have r : (1:ℚ)≤|(m:ℚ)| := by exact_mod_cast Int.one_le_abs e
  calc
    _≤|x| * |(m:ℚ)| := le_mul_of_one_le_right (abs_nonneg _) r
    _=_ := by rw [←abs_mul,h,abs_of_pos q]

theorem common_constant (h : (Bezout (G*A) (G*B) (G*E)).Infinite) :
    ∃ a : ℚ, G=C a := by
  suffices r : G.natDegree=0 from ⟨_,eq_C_of_natDegree_eq_zero r⟩
  by_contra v
  have t := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero v)
  obtain ⟨m,hm,x⟩ := clear_poly A
  obtain ⟨n,hn,y⟩ := clear_poly B
  obtain ⟨l,hl,z⟩ := clear_poly E
  have e := finite_small (G.abs_tendsto_atTop t) (G.abs_tendsto_atBot t) ((m*n*l:ℤ):ℚ)
  apply h
  refine e.subset ?_
  rintro i ⟨a,b,c,p⟩
  obtain ⟨u,hu⟩ := x i
  obtain ⟨v,hv⟩ := y i
  obtain ⟨w,hw⟩ := z i
  apply factor_bound (m:=a*n*l*u+b*m*l*v+c*m*n*w) (by positivity)
  push_cast
  rw [hu,hv,hw]
  simp only [eval_mul] at p
  linear_combination (m:ℚ)*n*l*p

theorem factor_cube {i : ℤ} {x : ℚ} (h : i ∈ Values (C x*A^3)) (v : A.eval (i:ℚ)≠0) :
    ∃ y : ℚ, x=y^3 := by
  obtain ⟨y,q⟩ := h
  rw [eval_mul,eval_C,eval_pow] at q
  exact ⟨y/A.eval (i:ℚ),by rw [div_pow,eq_div_iff (pow_ne_zero _ v)];exact q⟩

#print axioms common_constant
#print axioms factor_cube
end RigidCube

end ThreeCubesResearch.NX
