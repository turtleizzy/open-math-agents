import Dec30VTRing

/-! The real place of the cubic ring and reduction by its norm-one unit. -/
namespace ThreeCubesResearch.VT.Unit

set_option maxHeartbeats 2400000

structure Root (r : ℝ) : Prop where
  eq : r^3+6*r+4=0
  low : -63/100≤r
  high : r≤ -62/100

theorem exists_root : ∃ r, Root r := by
  obtain ⟨r,⟨l,h⟩,g⟩ := intermediate_value_Icc (f:=fun r : ℝ => r^3+6*r+4)
    (show (-63:ℝ)/100≤ -62/100 by norm_num) (by fun_prop)
    (show (0:ℝ)∈Set.Icc _ _ by constructor <;> norm_num)
  exact ⟨r,g,l,h⟩

def T.ev (x : T) (r : ℝ) := x.a+x.b*r+x.c*r^2
def T.B (x : T) (r : ℝ) := (x.b:ℝ)-r*x.c
def T.A (x : T) (r : ℝ) := 2*x.a-r*x.b-(12+r^2)*x.c
def T.factor (x : T) (r : ℝ) := x.A r^2+(24+3*r^2)*x.B r^2

variable {r : ℝ} (g : Root r) (x y : T)

include g

theorem eval_mul : (x.mul y).ev r=x.ev r*y.ev r := by
  unfold T.ev
  simp only [T.mul]
  push_cast
  linear_combination -(x.b*y.c+x.c*y.b+r*x.c*y.c)*g.eq

theorem formula : x.ev r*x.factor r=4*(x.N:ℝ) := by
  unfold T.ev T.factor T.A T.B T.N
  push_cast
  linear_combination (-12*(x.a:ℝ)*x.b*x.c+4*x.b^3+24*x.b*x.c^2+
    4*x.c^3*r^3+24*x.c^3*r-16*x.c^3)*g.eq

theorem unit_bound : 1<Q.ev r ∧ Q.ev r<64 := by
  simp only [T.ev,Q]
  norm_num
  constructor <;> nlinarith [g.low,g.high]

theorem shift (h : x.N=1) (i : ℤ) :
    ∃ y, y.N=1 ∧ y.ev r=Q.ev r^i*x.ev r ∧ (Orbit y → Orbit x) := by
  have l := (unit_bound g).1
  have z : Q.ev r≠0 := by linarith
  have e : P.ev r=(Q.ev r)⁻¹ := by
    apply Eq.symm
    apply inv_eq_of_mul_eq_one_right
    rw [←eval_mul g,qp]
    simp [E,T.ev]
  induction i using Int.induction_on with
  | zero => exact ⟨x,h,by simp,id⟩
  | succ i ih =>
    obtain ⟨y,a,b,c⟩ := ih
    exact ⟨Q.mul y,(qnorm y).trans a,
      by rw [eval_mul g,b,zpow_add₀ z,zpow_one];ring,fun j => c (orbit_Q y j)⟩
  | pred i ih =>
    obtain ⟨y,a,b,c⟩ := ih
    exact ⟨P.mul y,(pnorm y).trans a,
      by rw [eval_mul g,b,e,zpow_sub₀ z,zpow_one,div_eq_mul_inv];ring,
      fun j => c (orbit_P y j)⟩

theorem reduce (h : x.N=1) :
    ∃ y, y.N=1 ∧ 1/16≤y.ev r ∧ y.ev r≤4 ∧ (Orbit y → Orbit x) := by
  have f := formula g x
  rw [h,Int.cast_one] at f
  have l : 0 < x.ev r := by
    have w : 0≤x.factor r := by unfold T.factor; positivity
    by_contra! e
    linarith [mul_nonpos_of_nonpos_of_nonneg e w]
  obtain ⟨v,u⟩ := unit_bound g
  have z : 0<Q.ev r := by linarith
  obtain ⟨i,a,b⟩ := exists_mem_Ico_zpow (show 0<16*x.ev r by positivity) v
  obtain ⟨y,d,j,k⟩ := shift g x h (-i)
  rw [zpow_add₀ z.ne',zpow_one] at b
  rw [zpow_neg,inv_mul_eq_div] at j
  refine ⟨y,d,?_,?_,k⟩
  · rw [j,le_div_iff₀ (by positivity)]
    linarith
  rw [j,div_le_iff₀ (by positivity)]
  linarith [mul_lt_mul_of_pos_left u (show 0<Q.ev r^i by positivity)]

#print axioms exists_root
#print axioms formula
#print axioms reduce

end ThreeCubesResearch.VT.Unit
