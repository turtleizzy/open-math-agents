import Dec30VTFundamental

/-! Both coefficient choices have the signs and nondegeneracy required by the Pell argument. -/
namespace ThreeCubesResearch.VT

set_option maxHeartbeats 1800000

variable {n r w : ℤ}

structure Chart.Valid (p : Chart n) : Prop where
  positive : 0<p.disc
  left : p.a≠0
  right : p.l≠0

theorem Chart.Valid.unit {p : Chart n} (v : p.Valid) :
    ∃ e : p.Unit, Pell.IsFundamental e ∧ (p.Usable ↔ IsCoprime (3*n) e.y) :=
  p.fundamental v.positive v.left v.right

theorem Ordinary.valid (hn : n≠0) (hr : r≠0) : (chart hn hr).Valid := by
  refine ⟨discriminant hn hr,?_,?_⟩
  · change a n r≠0
    unfold a
    omega
  change l n r≠0
  unfold l
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hr)) hn)
  unfold a b
  omega

namespace Ramified

variable (v : Ramified w)

theorem determinant : 3*v.chart.disc =
    -(v.u^3*w*v.b)*(16*v.a^2+7*v.a*v.b+v.b^2) := by
  have h : v.a-v.b=48*v.u^3*w^3 := by unfold a b;linear_combination 48*v.root
  have g : 2*v.a+v.b=3*v.c := by unfold a b c;ring
  change 3*((v.s*v.b)^2-v.l*v.a*v.b)=_
  unfold s l
  linear_combination -v.u^3*w*v.b^2*h+8*v.u^3*w*v.a*v.b*g

theorem valid : v.chart.Valid := by
  have y := mul_ne_zero v.un v.wn
  have b : v.b≠0 := by unfold b;omega
  refine ⟨?_,?_,?_⟩
  · have r : 0< -(v.u*w)*v.b := by
      have z := v.values.2.1
      rcases lt_or_gt_of_ne y with u|u
      · have i : (v.u*w)^3<0 := by
          rw [pow_succ]
          exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero u.ne) u
        exact mul_pos (neg_pos.mpr u) (by omega)
      have i : 0<(v.u*w)^3 := by positivity
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos u) (by omega)
    have i : 0< -(v.u^3*w*v.b) := by
      rw [show -(v.u^3*w*v.b)=v.u^2*(-(v.u*w)*v.b) by ring]
      exact mul_pos (sq_pos_of_ne_zero v.un) r
    have h : 0<16*v.a^2+7*v.a*v.b+v.b^2 := by
      nlinarith [sq_nonneg (32*v.a+7*v.b),sq_pos_of_ne_zero b]
    have l := v.determinant
    linarith only [l,mul_pos i h]
  · change v.a≠0
    unfold a
    omega
  change v.l≠0
  unfold l
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ v.un)) v.wn)
    (by unfold c;omega)

#print axioms valid

end Ramified

end ThreeCubesResearch.VT
