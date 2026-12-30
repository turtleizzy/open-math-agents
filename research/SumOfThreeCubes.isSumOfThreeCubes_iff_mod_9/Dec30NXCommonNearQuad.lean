import Dec30NXCommonCube

/-! Lifting a root near zero when the linear term has bounded valuation. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {p a b c : ℤ}

theorem finite_order {d : ℕ} (h : Prime p) (i : ¬p^(d+1)∣b) :
    ∃ j : ℕ, j≤d ∧ ∃ u : ℤ, b=p^j*u ∧ IsCoprime u p := by
  induction d generalizing b with
  | zero =>
    exact ⟨0,le_rfl,b,by simp,(h.coprime_iff_not_dvd.mpr (by simpa using i)).symm⟩
  | succ d ih =>
    by_cases q : p∣b
    · obtain ⟨v,e⟩ := q
      have k : ¬p^(d+1)∣v := fun t => i (by
        rw [e,pow_succ, mul_comm _ v]
        exact mul_dvd_mul t (dvd_refl _))
      obtain ⟨j,l,u,w,g⟩ := ih k
      exact ⟨j+1,by omega,u,by rw [e,w,pow_succ];ring,g⟩
    exact ⟨0,by omega,b,by simp,(h.coprime_iff_not_dvd.mpr q).symm⟩

theorem near_quad (h : Prime p) (i : ¬p^5∣b) (l : p^12∣c) (a : ℤ) (k : ℕ) :
    ∃ s : ℤ, p^3∣s ∧ p^k∣a*s^2+b*s+c := by
  obtain ⟨j,e,u,r,g⟩ := finite_order (d:=4) h i
  have d : (p^j)^2*p^3*p∣p^12 := by
    rw [←pow_mul,←pow_add,←pow_succ]
    exact pow_dvd_pow _ (by omega)
  obtain ⟨v,t⟩ := d.trans l
  obtain ⟨x,_,z,w⟩ := quad (p:=p) (x:=0) (a:=a*p^3) (b:=u) (c:=p*v)
    (by simpa using dvd_mul_right p v) (by simpa using g) k
  refine ⟨p^j*p^3*x,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,(p^j)^2*p^3*z,?_⟩
  rw [r,t]
  linear_combination (p^j)^2*p^3*w

theorem derivative_order (h : Prime p) (i : ¬p^4∣a) : ¬p^5∣3*a := by
  intro v
  by_cases w : p∣3
  · obtain ⟨r,e⟩ := (h.associated_of_dvd Int.prime_three w).symm.dvd
    apply i
    apply (mul_dvd_mul_iff_left (show (3:ℤ)≠0 by decide)).mp
    exact (show 3*p^4∣p^5 by
      rw [show p^5=p*p^4 by ring]
      exact mul_dvd_mul ⟨r,e⟩ (dvd_refl _)).trans v
  have j := h.coprime_iff_not_dvd.mpr w
  exact i ((pow_dvd_pow _ (by decide : 4≤5)).trans (j.pow_left.dvd_of_dvd_mul_left v))

#print axioms near_quad
#print axioms derivative_order

end Common

end ThreeCubesResearch.NX
