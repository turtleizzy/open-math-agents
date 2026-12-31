import Dec30VTRootPeel
import Dec30VTRingSmall

/-! Reduction of the real quadratic unit modulo cubes. -/
namespace ThreeCubesResearch.VT.RootThree

set_option maxHeartbeats 2400000

def Value (a b u v : ℤ) := (a+b)*X u v+(a+3*b)*Y u v
def Fine (a b : ℤ) := ∀ u v, Value a b u v=1 → u^2-3*v^2=1
def Cycle (a b : ℤ) :=
  Fine a b ∧ Fine (2*a+3*b) (a+2*b) ∧ Fine (2*a-3*b) (-a+2*b)

variable {a b q : ℤ}

theorem neutral : Cycle 1 0 := by
  unfold Cycle
  constructor
  · intro u v h
    unfold Value X Y at h
    obtain ⟨i,j⟩ := Unit.thue (a:=u+v) (b:=v) (by linear_combination h)
    rw [j] at i ⊢
    norm_num at i
    rw [i]
    norm_num
  constructor
  · intro u v h
    unfold Value X Y at h
    ring_nf at h
    omega
  intro u v h
  unfold Value X Y at h
  obtain ⟨i,j⟩ := Unit.thue (a:=u-v) (b:=-v) (by linear_combination h)
  have e : v=0 := by omega
  rw [e] at i ⊢
  norm_num at i
  rw [i]
  norm_num

theorem Fine.neg (e : Fine a b) : Fine (-a) (-b) := by
  intro u v h
  have y := e (-u) (-v) (by unfold Value X Y at h ⊢;linear_combination h)
  simpa using y

theorem Cycle.neg (e : Cycle a b) : Cycle (-a) (-b) := by
  unfold Cycle
  simp only [show 2*(-a)+3*(-b)= -(2*a+3*b) by ring,
    show -a+2*(-b)= -(a+2*b) by ring,show 2*(-a)-3*(-b)= -(2*a-3*b) by ring,
    show - -a+2*(-b)= -(-a+2*b) by ring]
  exact ⟨e.1.neg,e.2.1.neg,e.2.2.neg⟩

theorem Cycle.up (e : Cycle a b) : Cycle (2*a+3*b) (a+2*b) := by
  refine ⟨e.2.1,?_,?_⟩
  · intro u v h
    have w := e.2.2 (2*u+3*v) (u+2*v)
      (by unfold Value X Y at h ⊢;linear_combination h)
    linear_combination w
  rw [show 2*(2*a+3*b)-3*(a+2*b)=a by ring,show -(2*a+3*b)+2*(a+2*b)=b by ring]
  exact e.1

theorem Cycle.down (e : Cycle a b) : Cycle (2*a-3*b) (-a+2*b) := by
  refine ⟨e.2.2,?_,?_⟩
  · rw [show 2*(2*a-3*b)+3*(-a+2*b)=a by ring,show 2*a-3*b+2*(-a+2*b)=b by ring]
    exact e.1
  intro u v h
  have w := e.2.1 (2*u-3*v) (-u+2*v)
    (by unfold Value X Y at h ⊢;linear_combination h)
  linear_combination w

theorem whole {a b : ℤ} (h : a^2-3*b^2=1) : Cycle a b := by
  by_cases z : b=0
  · rw [z] at h ⊢
    rcases show a=1 ∨ a= -1 by
      have y : (a-1)*(a+1)=0 := by linarith
      rcases mul_eq_zero.mp y with i|i <;> omega with rfl|rfl
    · exact neutral
    exact neutral.neg
  have move : (-a+2*b)^2<b^2 ∨ (a+2*b)^2<b^2 := by
    by_contra! g
    have t := mul_nonneg (sub_nonneg.mpr g.1) (sub_nonneg.mpr g.2)
    rw [show ((-a+2*b)^2-b^2)*((a+2*b)^2-b^2)=(a^2-b^2)*(a^2-9*b^2) by ring] at t
    have j : 1≤b^2 := by have := sq_pos_of_ne_zero z;omega
    exact (mul_neg_of_pos_of_neg (show 0<a^2-b^2 by linarith)
      (show a^2-9*b^2<0 by linarith)).not_ge t
  rcases move with g|g
  · have j := whole (a:=2*a-3*b) (b:=-a+2*b) (by linear_combination h)
    have k := j.up
    rw [show 2*(2*a-3*b)+3*(-a+2*b)=a by ring,show 2*a-3*b+2*(-a+2*b)=b by ring] at k
    exact k
  have j := whole (a:=2*a+3*b) (b:=a+2*b) (by linear_combination h)
  have k := j.down
  rw [show 2*(2*a+3*b)-3*(a+2*b)=a by ring,show -(2*a+3*b)+2*(a+2*b)=b by ring] at k
  exact k
termination_by b.natAbs
decreasing_by
  all_goals
    apply (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
    rw [←Int.natAbs_pow,←Int.natAbs_pow,←Int.ofNat_lt,Int.natCast_natAbs,
      Int.natCast_natAbs,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)]
    exact g

theorem obstruction (p : q≤ -2) (r : q%3=1) (h : (1-b)^2-3*b^2=q^3) : False := by
  obtain ⟨x,y,u,v,g,a,i,j⟩ := decomposition p r h
  have k := (whole g).1 u v (by unfold Value;linear_combination -i-j)
  omega

#print axioms neutral
#print axioms whole
#print axioms obstruction

end ThreeCubesResearch.VT.RootThree
