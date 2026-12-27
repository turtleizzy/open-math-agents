import Dec27MxHesse

/-! The exact reduced common denominator for integral points on the
two-variable cubic. -/
namespace ThreeCubesResearch.GUCone.Approx

structure Denom (n k w y g e u v : ℤ) : Prop where
  pos : 0 < g
  posE : 0 < e
  scale : w+y^2=g*e
  frame : k=g*(u-e*y)
  gap : n-y^3=g*(v-u)
  norm : u^2+u*v+v^2=g*e^3
  unit : IsCoprime e u

variable {n k w y g e u v : ℤ}

private theorem norm_positive {d A B : ℤ} (h : d^3=A^2+A*B+B^2) (hd : d≠0) :
    0 < d := by
  have ht : 0 ≤ d^3 := by nlinarith [sq_nonneg A,sq_nonneg B,sq_nonneg (A+B)]
  by_contra! hi
  rw [pow_succ] at ht
  exact (not_lt_of_ge ht) (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hd) (lt_of_le_of_ne hi hd))

theorem normalize_T (h : T n k w y=0) (hd : w+y^2≠0) :
    ∃ e u v : ℤ, Denom n k w y (Int.gcd (w+y^2) k) e u v := by
  have h0 := sub_eq_zero.mp ((T_eq n k w y).symm.trans h)
  have hg := Int.gcd_pos_of_ne_zero_left k hd
  obtain ⟨e,t,hc,ee,et⟩ := Int.exists_gcd_one hg
  let g : ℤ := Int.gcd (w+y^2) k
  have gp : 0 < g := by unfold g;exact_mod_cast hg
  have gg : w+y^2=g*e := ee.trans (mul_comm _ _)
  have gt : k=g*t := et.trans (mul_comm _ _)
  let u := t+y*e
  have ea : y*(w+y^2)+k=g*u := by unfold u;rw [gg,gt];ring
  have db : g ∣ w*y+n+k := by
    apply (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp
    refine ⟨(w*y+n+k-g*u)*e^3+u^3,?_⟩
    rw [ea,gg] at h0
    linear_combination (g*u-(w*y+n+k))*h0
  obtain ⟨v,ev⟩ := db
  have he := norm_positive h0 hd
  rw [gg] at he
  refine ⟨e,u,v,gp,pos_of_mul_pos_right he gp.le,gg,?_,?_,?_,?_⟩
  · unfold u
    linear_combination gt
  · linear_combination ev-ea
  · rw [ea,ev,gg] at h0
    apply mul_left_cancel₀ (pow_ne_zero 2 gp.ne')
    linear_combination -h0
  exact (Int.isCoprime_iff_gcd_eq_one.mpr hc).add_mul_right_right y

namespace Denom

theorem cube (h : Denom n k w y g e u v) :
    (-u)^3+(e*y)^3+v^3=e^3*n ∧ K (-u) (e*y) v=e^3*k := by
  constructor
  · linear_combination (v-u)*h.norm-e^3*h.gap
  unfold K
  linear_combination (u-e*y)*h.norm-e^3*h.frame

theorem no_three (h : Denom n k w y g e u v) : IsCoprime e 3 := by
  apply IsCoprime.symm
  apply Int.prime_three.coprime_iff_not_dvd.mpr
  intro hd
  have h9 : 9∣u^2+u*v+v^2 := by
    rw [h.norm]
    obtain ⟨t,ht⟩ := hd
    exact ⟨3*g*t^3,by rw [ht];ring⟩
  exact Int.prime_three.not_isUnit ((coprime_factor h.unit hd).isUnit_of_dvd (norm_three h9).1)

theorem unit_v (h : Denom n k w y g e u v) : IsCoprime e v := by
  have he : v*(u+v) ≡ -(u^2) [ZMOD e] :=
    Int.modEq_iff_dvd.mpr ⟨-g*e^2,by linear_combination -h.norm⟩
  exact (coprime_mod he (h.unit.pow_right.neg_right)).of_mul_right_left

theorem unit_gap (h : Denom n k w y g e u v) : IsCoprime e (v-u) := by
  have he : (v-u)*(v+2*u) ≡ -(3*u^2) [ZMOD e] :=
    Int.modEq_iff_dvd.mpr ⟨-g*e^2,by linear_combination -h.norm⟩
  exact (coprime_mod he (h.no_three.mul_right h.unit.pow_right).neg_right).of_mul_right_left

theorem iff_one (h : Denom n k w y g e u v) :
    (w+y^2∣k ↔ e=1) ∧ (w+y^2∣n-y^3 ↔ e=1) := by
  have hh {a : ℤ} (ha : IsCoprime e a) : g*e∣g*a ↔ e=1 := by
    rw [mul_dvd_mul_iff_left h.pos.ne']
    refine ⟨fun hd => ?_,by intro he;rw [he];simp⟩
    have he := Int.isUnit_iff.mp (ha.isUnit_of_dvd hd)
    have := h.posE
    omega
  rw [h.scale,h.frame,h.gap]
  exact ⟨hh (by simpa [sub_eq_add_neg,mul_comm] using h.unit.add_mul_right_right (-y)),
    hh h.unit_gap⟩

end Denom
#print axioms normalize_T
#print axioms Denom.iff_one
end ThreeCubesResearch.GUCone.Approx
