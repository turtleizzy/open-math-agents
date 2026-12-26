import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Numerators on the two fixed-core Mordell curves with pair sums
 9 times a prime and 9 divided by that prime. -/

namespace ThreeCubesResearch.Dec26ThuePrimePairSum

theorem unit_plane (m u v : ℤ) (h : v^2+v=u^3+m-7) :
    (5+v)^3+(4-v)^3+(-3*u)^3=27*m := by
  linear_combination 27*h

theorem reciprocal (m l a b q : ℤ)
    (h : b^2+b*q^3=a^3+(m*l^3-7)*q^6) :
    (5*q^3+b)^3+(4*q^3-b)^3+(-3*a*q)^3=27*m*(l*q^3)^3 := by
  linear_combination 27*q^3*h

theorem direct (m l g a b q : ℤ) (hl : l^3=2*g+1)
    (h : b^2+b*q^3=a^3+(m*(2*g+1)-27*g^2-27*g-7)*q^6) :
    ((9*g+5)*q^3+b)^3+((9*g+4)*q^3-b)^3+(-3*a*l*q)^3 =
      27*m*(l^2*q^3)^3 := by
  have hp :
      ((9*g+5)*q^3+b)^3+((9*g+4)*q^3-b)^3 =
        27*(2*g+1)*q^3*(a^3+m*(2*g+1)*q^6) := by
    linear_combination 27*(2*g+1)*q^3*h
  rw [hp, ← hl]
  ring

theorem direct_local (m l x t : ℤ) :
    x^3+(9*l-x)^3+(3*t)^3=27*m ↔
    4*m=4*t^3+27*l^3+l*(2*x-9*l)^2 := by
  constructor
  · intro h
    linarith only [show 27*(4*m-(4*t^3+27*l^3+l*(2*x-9*l)^2))=0 by
      linear_combination -4*h]
  · intro h
    linarith only [show 4*(x^3+(9*l-x)^3+(3*t)^3-27*m)=0 by
      linear_combination -27*h]

theorem first_num_unit {p q b : ℤ} (hp : p ∣ q) (hb : ¬p ∣ b) (c : ℤ) :
    ¬p ∣ c*q^3+b := by
  have hdq : p ∣ q^3 := dvd_pow hp (by decide : 3 ≠ 0)
  exact fun h => hb ((dvd_add_right (dvd_mul_of_dvd_right hdq c)).mp h)

/-- No prime of the proposed reciprocal denominator divides both pair
numerators. The input hypothesis is precisely integral lowest terms at q. -/
theorem reciprocal_primitive {p l q b : ℤ} (hpr : Prime p)
    (hp : p ∣ l*q^3) (hl : ¬p ∣ 9 ∨ ¬p ∣ l)
    (hb : p ∣ q → ¬p ∣ b) : ¬(p ∣ 5*q^3+b ∧ p ∣ 4*q^3-b) := by
  rintro ⟨h1,h2⟩
  by_cases hq : p ∣ q
  · exact first_num_unit hq (hb hq) 5 h1
  · have hq3 : ¬p ∣ q^3 := fun h => hq (hpr.dvd_of_dvd_pow h)
    have hpl := (hpr.dvd_or_dvd hp).resolve_right hq3
    have h9n : ¬p ∣ 9 := hl.resolve_right (not_not_intro hpl)
    have hsum : p ∣ 9*q^3 := by
      rw [show 9*q^3 = 5*q^3+b+(4*q^3-b) by ring]
      exact dvd_add h1 h2
    exact h9n ((hpr.dvd_or_dvd hsum).resolve_right hq3)

/-- At multiples of the direct base point approaching infinity at l,
every prime of its candidate denominator already divides q. -/
theorem direct_primitive {p l q b : ℤ} (hpr : Prime p) (hlq : l ∣ q)
    (hp : p ∣ l^2*q^3) (hb : p ∣ q → ¬p ∣ b) (c : ℤ) :
    ¬p ∣ c*q^3+b := by
  have hq : p ∣ q := (hpr.dvd_or_dvd hp).elim
    (fun h => (hpr.dvd_of_dvd_pow h).trans hlq) hpr.dvd_of_dvd_pow
  exact first_num_unit hq (hb hq) c

/-- At a singular reduction the square coordinate gains the second
power required by the pair map. -/
theorem cusp_lift {p a y c k : ℤ} (hp : Prime p) (ha : p ∣ a)
    (hy : y^2=c*a^3+p^3*k) : p^2 ∣ y := by
  obtain ⟨r, rfl⟩ := ha
  have hd : p ∣ y^2 := ⟨p^2*(c*r^3+k), by rw [hy]; ring⟩
  obtain ⟨s, hs⟩ := hp.dvd_of_dvd_pow hd
  rw [hs] at hy
  have hz : p^2*(s^2-p*(c*r^3+k))=0 := by linear_combination hy
  have hps : p ∣ s^2 := ⟨c*r^3+k,
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hp.ne_zero))⟩
  obtain ⟨t, ht⟩ := hp.dvd_of_dvd_pow hps
  exact ⟨t, by rw [hs, ht]; ring⟩

theorem cusp_identity (m l g a b q : ℤ) (hl : l^3=2*g+1)
    (h : b^2+b*q^3=a^3+(m*(2*g+1)-27*g^2-27*g-7)*q^6) :
    (2*b+q^3)^2=4*a^3+l^3*(4*m-27*l^3)*q^6 := by
  rw [hl]
  linear_combination 4*h

theorem example_nonidentity :
    (77011:ℤ)^3+75989^3+(-5790)^3=27*33160*1000^3 := by decide

theorem example_integral :
    (6125:ℤ)^3+6124^3+(-21)^3=27*17016809944 := by decide

private theorem three_dvd_of_mod9 {a : ℤ}
    (h : 3*(a : ZMod 9)=0) : (3 : ℤ) ∣ a := by
  have hz : ((3*a : ℤ) : ZMod 9)=0 := by push_cast; exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp hz
  change 3*a=9*k at hk
  exact ⟨k, by linarith⟩

/-- A putative two-torsion point on any rational pair-sum plane at
the hard core yields this homogeneous cubic after clearing denominators.
Every integral solution is imprimitive at three. -/
theorem hard_two_division (m a b c : ℤ)
    (hm : (m : ZMod 9)=4 ∨ (m : ZMod 9)=5)
    (he : 4*a^3+b^3=108*m*c^3) : (3 : ℤ) ∣ a ∧ 3 ∣ b ∧ 3 ∣ c := by
  have vanish : ∀ i j : ZMod 9, 4*i^3+j^3=0 → 3*i=0 ∧ 3*j=0 := by decide
  have h0 := congrArg (fun t : ℤ => (t : ZMod 9)) he
  push_cast at h0
  rw [show (108 : ZMod 9)=0 by decide] at h0
  simp only [zero_mul] at h0
  have hab := vanish _ _ h0
  obtain ⟨A, hA⟩ := three_dvd_of_mod9 hab.1
  obtain ⟨B, hB⟩ := three_dvd_of_mod9 hab.2
  refine ⟨⟨A,hA⟩, ⟨B,hB⟩, three_dvd_of_mod9 ?_⟩
  have hcancel : 4*A^3+B^3=4*m*c^3 := by
    rw [hA, hB] at he
    linarith only [show 27*(4*A^3+B^3-4*m*c^3)=0 by linear_combination he]
  have hres := congrArg (fun t : ℤ => (t : ZMod 9)) hcancel
  push_cast at hres
  have neg : ∀ i j : ZMod 9, 4*i^3+j^3≠2 ∧ 4*i^3+j^3≠7 := by decide
  have red : ∀ h k : ZMod 9, h=4 ∨ h=5 → 3*k≠0 → 4*h*k^3=2 ∨ 4*h*k^3=7 := by decide
  by_contra hc
  exact (red _ _ hm hc).elim
    (fun ha => (neg _ _).1 (hres.trans ha)) (fun ha => (neg _ _).2 (hres.trans ha))

#print axioms unit_plane
#print axioms reciprocal
#print axioms direct
#print axioms direct_local
#print axioms reciprocal_primitive
#print axioms direct_primitive
#print axioms cusp_lift
#print axioms cusp_identity
#print axioms example_nonidentity
#print axioms example_integral
#print axioms hard_two_division

end ThreeCubesResearch.Dec26ThuePrimePairSum
