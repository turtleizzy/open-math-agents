import Dec26NormCancel
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Squarefree.Basic

/-! Simultaneous obstruction at two and three for pairs of rational cubes
with an integral residual. The obstruction can use a rational point on
the companion Mordell curve, with no condition on its denominator. -/
namespace ThreeCubesResearch.NormParity

theorem forced_factor {a v X Y t : ℤ}
    (ha : a%4=2 ∨ a%4=3) (hv : (v^2-a^3)%4=1) (v3 : ¬ 3∣v)
    (vac : IsCoprime v a)
    (ht : 0<t) (prim : IsCoprime X t)
    (eq : X^3+Y^3=2*(v^2-a^3)*t^3) : 2∣t ∨ (3∣a ∧ 3∣t) := by
  by_contra! h
  obtain ⟨m,l,hX,_,e⟩ := midpoint eq
  have he : v^2-a^3≠0 := by omega
  have hm := left_ne_zero_of_mul (show m*(m^2+3*l^2)≠0 by
    rw [← e]; exact mul_ne_zero he (pow_ne_zero _ ht.ne'))
  have red : ∃ c b g : ℤ, c≠0 ∧ 0<b ∧ IsCoprime c b ∧ m=c*g ∧ t=b*g := by
    rcases lt_or_gt_of_ne hm with hn|hp
    · obtain ⟨c,b,g,hc,hb,cb,ec,eb⟩ := gcd_pair (neg_pos.mpr hn) ht
      exact ⟨-c,b,g,by omega,hb,cb.neg_left,by rw [neg_mul,← ec,neg_neg],eb⟩
    · obtain ⟨c,b,g,hc,hb,cb,ec,eb⟩ := gcd_pair hp ht
      exact ⟨c,b,g,hc.ne',hb,cb,ec,eb⟩
  obtain ⟨c,b,g,hc,hb,cb,ec,eb⟩ := red
  have hg := Int.pos_of_mul_pos_right (show 0<b*g by omega) hb
  rw [hX,ec,eb] at prim
  rw [eb] at h
  refine impossible_midpoint hc hb hg cb ha hv v3 vac h.1 (by tauto) prim ?_
  rw [ec,eb] at e
  apply mul_left_cancel₀ hg.ne'
  linear_combination e

private theorem rat_data {x y : ℚ} {D : ℤ} (e : x^3+y^3=D) :
    IsCoprime x.num (x.den:ℤ) ∧ x.num^3+y.num^3=D*(x.den:ℤ)^3 := by
  have hd : x.den=y.den := by
    apply Nat.pow_left_injective (by decide : (3:ℕ) ≠ 0)
    have he : x^3=((D:ℤ):ℚ)-y^3 := eq_sub_iff_add_eq.mpr e
    simpa only [Rat.intCast_sub_den,Rat.den_pow] using congrArg Rat.den he
  refine ⟨Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced),?_⟩
  have h : (x.num:ℚ)^3+(y.num:ℚ)^3=(D:ℚ)*(x.den:ℚ)^3 := by
    rw [← Rat.mul_den_eq_num,← Rat.mul_den_eq_num,← hd]
    linear_combination (x.den:ℚ)^3*e
  exact_mod_cast h

theorem rational_obstruction {a v : ℤ} {x y : ℚ}
    (ha : a%4=2 ∨ a%4=3) (hv : (v^2-a^3)%4=1) (v3 : ¬ 3∣v)
    (vac : IsCoprime v a)
    (e : x^3+y^3=((2*(v^2-a^3):ℤ):ℚ)) :
    2∣x.den ∨ (3∣a ∧ 3∣x.den) := by
  obtain ⟨prim,eq⟩ := rat_data e
  have h := forced_factor ha hv v3 vac (by exact_mod_cast x.den_pos) prim eq
  exact_mod_cast h

/-- A denominator test from a point (a/e²,v/e³) on V²=A³+M. -/
theorem companion {a v M e : ℤ} {x y : ℚ}
    (ha : a%4=2 ∨ a%4=3) (hv : (v^2-a^3)%4=1) (v3 : ¬ 3∣v)
    (vac : IsCoprime v a) (pt : v^2-a^3=M*e^6)
    (h : x^3+y^3=((2*M:ℤ):ℚ)) :
    2∣x.den ∨ (3∣a ∧ 3∣x.den) := by
  have hj : ((↑(e^2:ℤ):ℚ)*x)^3+((↑(e^2:ℤ):ℚ)*y)^3=((2*(v^2-a^3):ℤ):ℚ) := by
    rw [pt]
    push_cast at h ⊢
    linear_combination (e:ℚ)^6*h
  have div : ((↑(e^2:ℤ):ℚ)*x).den ∣ x.den := by
    simpa only [Rat.den_intCast,one_mul] using Rat.mul_den_dvd (↑(e^2:ℤ):ℚ) x
  rcases rational_obstruction ha hv v3 vac hj with h2|⟨h3,hd⟩
  · exact Or.inl (dvd_trans h2 div)
  · exact Or.inr ⟨h3,dvd_trans hd div⟩

theorem squarefree_companion {a v M e : ℤ} {x y : ℚ}
    (ha : a%4=2 ∨ a%4=3) (hv : (v^2-a^3)%4=1) (v3 : ¬ 3∣v)
    (sf : Squarefree M) (ae : IsCoprime a e) (pt : v^2-a^3=M*e^6)
    (h : x^3+y^3=((2*M:ℤ):ℚ)) :
    2∣x.den ∨ (3∣a ∧ 3∣x.den) := by
  apply companion ha hv v3 _ pt h
  let d : ℤ := v.gcd a
  have dv : d∣v := Int.gcd_dvd_left v a
  have da : d∣a := Int.gcd_dvd_right v a
  have dm : d*d∣M := by
    apply ((ae.of_isCoprime_of_dvd_left da).pow_right (n:=6)).mul_left
      (ae.of_isCoprime_of_dvd_left da |>.pow_right) |>.dvd_of_dvd_mul_right
    rw [← pt, pow_succ a 2, sq v, sq a]
    exact dvd_sub (mul_dvd_mul dv dv) (dvd_mul_of_dvd_left (mul_dvd_mul da da) _)
  have du := Int.isUnit_iff.mp (sf d dm)
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  unfold d at du
  omega

theorem test34 : (631/182:ℚ)^3+(-359/182:ℚ)^3=34 ∧
    ∀ x y : ℚ, x^3+y^3=34 → 2∣x.den := by
  refine ⟨by norm_num,?_⟩
  intro x y h
  have q := rational_obstruction (a:=2) (v:=5) (x:=x) (y:=y)
    (by decide) (by decide) (by decide)
    (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)) (by norm_num; exact h)
  exact q.resolve_right (fun a => (by decide : ¬(3:ℤ)∣2) a.1)

end ThreeCubesResearch.NormParity
