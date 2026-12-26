import Dec26CubicTwo
import Mathlib.Tactic.FieldSimp

/-! A rational norm from ℚ(∛2) excludes all pairs integral at 2 when
the odd coefficient lies in the signed residue class of two modulo nine. -/

namespace ThreeCubesResearch.NormAtTwo
open DyadicNorm CubicJacobi

def form {R : Type*} [CommRing R] (a b c : R) : R :=
  a^3 + 2*b^3 + 4*c^3 - 6*a*b*c

theorem homogeneous {R : Type*} [CommRing R] (a b c t : R) :
    form (t*a) (t*b) (t*c) = t^3*form a b c := by unfold form; ring

theorem pivot {R : Type*} [CommRing R] (a b c : R) :
    (2*c^2-a*b)^3 - 2*(b^2-a*c)^3 = (2*c^3-b^3)*form a b c := by
  unfold form
  ring

theorem vanish {F : Type*} [Field F] {a b c : F} (h : form a b c = 0)
    (nc : ∀ x : F, x^3≠2) : a=0 ∧ b=0 ∧ c=0 := by
  have aux (s t : F) (eq : s^3=2*t^3) : s=0 ∧ t=0 := by
    by_cases ht : t=0
    · exact ⟨by simpa [ht] using eq,ht⟩
    · exact (nc (s/t) (by rw [div_pow,div_eq_iff (pow_ne_zero 3 ht),eq])).elim
  obtain ⟨h1,h2⟩ := aux (2*c^2-a*b) (b^2-a*c) (sub_eq_zero.mp (by rw [pivot,h,mul_zero]))
  obtain ⟨hb,hc⟩ := aux b c (by linear_combination b*h2-c*h1)
  exact ⟨by simpa [form,hb,hc] using h,hb,hc⟩

theorem divides {p : ℕ} (hp : p.Prime) (nc : ∀ x : ZMod p, x^3≠2) {a b c : ℤ}
    (h : (p:ℤ) ∣ form a b c) : (p:ℤ)∣a ∧ (p:ℤ)∣b ∧ (p:ℤ)∣c := by
  let : Fact p.Prime := ⟨hp⟩
  have he : form (a:ZMod p) (b:ZMod p) (c:ZMod p) = 0 := by
    simpa [form] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  obtain ⟨ha,hb,hc⟩ := vanish he nc
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb,
    (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc⟩

theorem strict {x y : ℤ} {p : ℕ} (hp : p.Prime) (hx : x≠0) (he : x=(p:ℤ)^3*y) :
    y.natAbs < x.natAbs := by
  have hy : y≠0 := by rintro rfl; exact hx (by rw [he,mul_zero])
  have big : 1 < p^3 := one_lt_pow₀ hp.one_lt (by decide)
  rw [he,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right big (Int.natAbs_pos.mpr hy)

theorem cleared {D a b c w x y t : ℤ} (hd : TwoClass D) (odd : ¬2∣D)
    (hw : w≠0) (he : form a b c=D*w^3) (eq : x^3+y^3=D*t^3) : 2∣t := by
  by_cases good : Supported D
  · exact even_den good hd odd eq
  unfold Supported at good
  push Not at good
  obtain ⟨p,hp,sp,pd,hn⟩ := good
  have nc : ∀ z : ZMod p, z^3≠2 := fun z hz => hn (principal_of_cube p hp sp ⟨z,hz⟩)
  have dv : (p:ℤ) ∣ form a b c := by rw [he]; exact dvd_mul_of_dvd_left pd _
  obtain ⟨⟨u,ha⟩,⟨v,hb⟩,⟨r,hc⟩⟩ := divides hp nc dv
  have hs : form a b c=(p:ℤ)^3*form u v r := by rw [ha,hb,hc,homogeneous]
  have dn : D≠0 := fun h => odd (h.symm ▸ dvd_zero _)
  have lt := strict hp (show form a b c≠0 by rw [he]; exact mul_ne_zero dn (pow_ne_zero 3 hw)) hs
  have hpr := Nat.prime_iff_prime_int.mp hp
  have hpc := pow_ne_zero 3 hpr.ne_zero
  by_cases pw : (p:ℤ)∣w
  · obtain ⟨s,hw'⟩ := pw
    have sn : s≠0 := by rintro rfl; exact hw (by rw [hw',mul_zero])
    have h' : form u v r=D*s^3 := by
      apply mul_left_cancel₀ hpc
      rw [← hs,he,hw']; ring
    exact cleared hd odd sn h' eq
  · have cp : IsCoprime ((p:ℤ)^3) (w^3) :=
      (hpr.coprime_iff_not_dvd.mpr pw).pow_left.pow_right
    obtain ⟨d,hpd⟩ := cp.dvd_of_dvd_mul_right ⟨form u v r,he.symm.trans hs⟩
    have od : ¬2∣d := fun h => odd (by rw [hpd]; exact dvd_mul_of_dvd_right h _)
    have h' : form u v r=d*w^3 := by
      apply mul_left_cancel₀ hpc
      rw [← hs,he,hpd];ring
    have e' : x^3+y^3=d*((p:ℤ)*t)^3 := by rw [eq,hpd];ring
    have op : ¬(2:ℤ)∣(p:ℤ) := fun h => odd (dvd_trans h pd)
    exact (Int.prime_two.dvd_or_dvd (cleared (remove_cube hd hpd) od hw h' e')).resolve_left op
termination_by (form a b c).natAbs
decreasing_by all_goals exact lt

end ThreeCubesResearch.NormAtTwo
