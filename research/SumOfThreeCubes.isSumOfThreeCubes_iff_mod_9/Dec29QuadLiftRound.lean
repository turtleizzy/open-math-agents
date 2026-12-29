import Dec29QuadLiftSplit

/-! Reducing integer points in a rational tangent plane without dividing any coordinate. -/
namespace ThreeCubesResearch.QuadLift

open Stride Splice

variable {A U V T : Vec} {q D M L : ℤ}

theorem reduced_coord {d t k l a u v : ℤ}
    (hn : d≠0) (dn : D≠0) (qn : 0< q) (x : |a|≤ M) (y : |u|≤ L) (z : |v|≤ L)
    (e : d*D*t=d*a+k%(d*D*q)*u+l%(d*D*q)*v) :
    |t|≤ M+q*L+q*L := by
  have h := mul_ne_zero hn dn
  have hq := mul_ne_zero h qn.ne'
  have r (i b : ℤ) (r : |b|≤ L) : |i%(d*D*q)*b|≤ |d*D| *(q*L) := by
    have s : |i%(d*D*q)|≤ |d*D*q| := by
      rw [abs_of_nonneg (Int.emod_nonneg i hq), Int.abs_eq_natAbs (d*D*q)]
      exact (Int.emod_lt i hq).le
    rw [abs_mul,←mul_assoc]
    rw [abs_mul,abs_of_pos qn] at s
    exact mul_le_mul s r (abs_nonneg _) (by positivity)
  apply le_of_mul_le_mul_left _ (abs_pos.mpr h)
  rw [← abs_mul,e,mul_add,mul_add]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ (r k u y))) (r l v z))
  rw [abs_mul,abs_mul]
  exact mul_le_mul (le_mul_of_one_le_right (abs_nonneg d) (by have:=abs_pos.mpr dn;omega))
    x (abs_nonneg _) (by positivity)

theorem Pair.reduce (p : Pair A U V) (nz : A 0≠0) (dn : D≠0) (qn : 0< q)
    (x : polar (D • T - A) A=0) (z : Box M A) (u : Box L U) (v : Box L V) :
    ∃ r s : ℤ, Box (M+q*L+q*L) (mix 1 q T (mix r s U V)) := by
  obtain ⟨d,k,l,hn,e⟩ := p.span nz x
  refine ⟨-(k/(d*D*q)),-(l/(d*D*q)),fun i => ?_⟩
  have f : d*(D*T i-A i)=k*U i+l*V i := congrFun e i
  unfold mix
  rw [one_mul]
  exact reduced_coord hn dn qn (z i) (u i) (v i) (split_coord f)

#print axioms reduced_coord
#print axioms Pair.reduce

end ThreeCubesResearch.QuadLift
