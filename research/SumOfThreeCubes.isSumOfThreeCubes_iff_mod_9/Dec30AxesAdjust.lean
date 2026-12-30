import Dec30AxesComplete

/-! Use the larger coordinate of the first vector to reduce the second vector. -/
namespace ThreeCubesResearch.Axes

variable {a b B x y u v R J K : ℤ}

theorem reduce_x (p : 0< J) (a : J≤ |x|) (c : |x|≤ R) (l : |y|≤ R)
    (t : |x*v-y*u|≤ R*R) (e : R≤ K) (k : R*R≤ J*K) :
    ∃ i : ℤ, |u+i*x|≤2*K ∧ |v+i*y|≤2*K := by
  have xp := p.trans_le a
  have xn : x≠0 := abs_pos.mp xp
  have ep := (xp.trans_le c).trans_le e
  let i := -(u/x)
  have g : |u+i*x|≤ R := by
    have eq : u+i*x=u%x := by unfold i;rw [Int.emod_def];ring
    rw [eq,abs_of_nonneg (Int.emod_nonneg _ xn)]
    exact (Int.emod_lt_abs u xn).le.trans c
  refine ⟨i,by omega,?_⟩
  apply le_of_mul_le_mul_left _ xp
  rw [←abs_mul,show x*(v+i*y)=x*v-y*u+y*(u+i*x) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  have z := mul_le_mul l g (abs_nonneg _) (xp.le.trans c)
  have m := k.trans (mul_le_mul_of_nonneg_right a ep.le)
  exact (add_le_add (t.trans m) (z.trans m)).trans_eq (by ring)

theorem adjust (p : 0< J) (g : J≤ max |x| |y|) (c : |x|≤ R) (l : |y|≤ R)
    (t : |x*v-y*u|≤ R*R) (e : R≤ K) (k : R*R≤ J*K) :
    ∃ i : ℤ, |u+i*x|≤2*K ∧ |v+i*y|≤2*K := by
  rcases le_max_iff.mp g with q|q
  · exact reduce_x p q c l t e k
  · rw [abs_sub_comm] at t
    obtain ⟨i,f,z⟩ := reduce_x p q l c t e k
    exact ⟨i,z,f⟩

structure SmallBasis (a b B R : ℤ) extends BlockBasis a b B R where
  other1 : |u|≤ R
  other2 : |v|≤ R

theorem BlockBasis.reduce (h : BlockBasis a b B R) (bp : 0< B) (p : 0< J)
    (g : J≤ max |h.x| |h.y|) (t : B≤ R*R) (e : R≤ K) (k : R*R≤ J*K) :
    Nonempty (SmallBasis a b B (2*K)) := by
  obtain ⟨i,f,z⟩ := adjust p g h.left h.right (u:=h.u) (v:=h.v)
    (by rw [h.area,abs_of_pos bp];exact t) e k
  have v : R≤2*K := by have := (abs_nonneg _).trans h.left;omega
  exact ⟨⟨⟨h.x,h.y,h.u+i*h.x,h.v+i*h.y,h.first,h.second.plus h.first i,
    h.left.trans v,h.right.trans v,by linear_combination h.area⟩,f,z⟩⟩

#print axioms BlockBasis.reduce

end ThreeCubesResearch.Axes
