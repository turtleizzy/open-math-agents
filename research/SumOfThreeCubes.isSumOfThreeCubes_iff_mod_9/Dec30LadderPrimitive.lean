import Dec30LadderValue

/-! The two evaluations give a common nonzero multiple of the primitive powers. -/
namespace ThreeCubesResearch.Ladder

open Polynomial

variable {l : ℕ} {P Q A B U V : ℚ[X]} {d : Sample} {z w M N K : ℤ}

theorem powers (p : d.x≠0) (g : d.g≠0) (h : Fits P Q d)
    (e : A*P+B*Q=1) (f : U*P+V*Q=X^(l+2))
    (a : 0< M) (b : 0< N)
    (i : (z:ℚ)=M*(d.x:ℚ)^l*value A B d) (j : (w:ℚ)=N*(d.x:ℚ)^l*value U V d) :
    z*N≠0 ∧ (z*N)*d.y^(l+2)=(w*M)*d.x^(l+2) := by
  have t : (d.x:ℚ)≠0 := by exact_mod_cast p
  obtain ⟨r,q⟩ := value_ne p g h e
  have rel : value U V d=value A B d*(dir d)^(l+2) := by
    apply mul_right_cancel₀ q
    rw [mul_right_comm (value A B d),value_eq h,value_eq h,f,e,
      eval_pow,eval_X,eval_one,mul_one]
  have u : z≠0 := by
    have : (z:ℚ)≠0 := by rw [i];exact mul_ne_zero (by positivity) r
    exact_mod_cast this
  refine ⟨mul_ne_zero u b.ne',?_⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [i,j,rel,dir,div_pow]
  field_simp

theorem primitive_lower (p : d.x≠0) (gc : IsCoprime d.x d.y) (nz : z≠0)
    (rel : z*d.y^(l+2)=w*d.x^(l+2))
    (u : |z|≤ K*height d^l) (v : |w|≤ K*height d^l) : height d^2≤ K := by
  have co : IsCoprime (d.x^(l+2)) (d.y^(l+2)) := gc.pow
  obtain ⟨a,t⟩ := co.dvd_of_dvd_mul_right (show d.x^(l+2)∣z*d.y^(l+2) by
    rw [rel];exact dvd_mul_left _ _)
  have at1 : 1≤ |a| := by
    have ne : a≠0 := fun h => nz (by rw [t,h,mul_zero])
    exact abs_pos.mpr ne
  have wt : w=d.y^(l+2)*a := by
    apply mul_right_cancel₀ (pow_ne_zero (l+2) p)
    rw [←rel,t]
    ring
  apply le_of_mul_le_mul_right _ (pow_pos (height_pos p) l)
  rw [←pow_add,add_comm 2 l]
  rcases le_total |d.x| |d.y| with k|k
  · rw [wt,abs_mul,abs_pow] at v
    apply le_trans _ v
    rw [height,max_eq_right k]
    exact le_mul_of_one_le_right (by positivity) at1
  · rw [t,abs_mul,abs_pow] at u
    apply le_trans _ u
    rw [height,max_eq_left k]
    exact le_mul_of_one_le_right (by positivity) at1

#print axioms powers
#print axioms primitive_lower

end ThreeCubesResearch.Ladder
