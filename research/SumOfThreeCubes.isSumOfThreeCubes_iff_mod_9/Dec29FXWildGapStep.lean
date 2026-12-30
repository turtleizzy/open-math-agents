import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A gap for differences of unit multiples of cubes. -/
namespace ThreeCubesResearch.FX.WildGap

structure Reduction (K S : Type*) [CommRing K] [CommRing S] where
  p : K
  e : ℕ
  w : K
  prime : Prime p
  pos : 0 < e
  unit : IsUnit w
  three : 3 = p^e * w
  f : K →+* S
  onto : Function.Surjective f
  ker : ∀ x, f x = 0 ↔ p ∣ x
  total : ∀ a b : S, a ∣ b ∨ b ∣ a

namespace Reduction
variable {K S : Type*} [CommRing K] [CommRing S] [IsDomain K] [IsDomain S]
  [GCDMonoid K]
variable (r : Reduction K S)
variable {a b c d u v h y z : K} {i l j : ℕ}

omit [IsDomain K] [IsDomain S] [GCDMonoid K] in
theorem uniformizer : r.f r.p = 0 := (r.ker _).mpr dvd_rfl

omit [IsDomain K] [IsDomain S] [GCDMonoid K] in
theorem vanish {n : ℕ} (hn : 0 < n) : r.f (r.p^n) = 0 := by
  rw [map_pow,r.uniformizer,zero_pow hn.ne']

omit [IsDomain K] [IsDomain S] [GCDMonoid K] in
theorem lift (h : r.f b ∣ r.f d) : ∃ x y, d = b*x + r.p*y := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨x,hx⟩ := r.onto v
  obtain ⟨y,hy⟩ := (r.ker (d-b*x)).mp (by rw [map_sub,map_mul,hx,hv,sub_self])
  exact ⟨x,y,sub_eq_iff_eq_add'.mp hy⟩

omit [IsDomain K] [GCDMonoid K] in
include r in
theorem cube_case {B D W : S} (h : B^3 ∣ D^3 + W*B^2*D) : B ∣ D := by
  rcases r.total B D with he | ⟨t,ht⟩
  · exact he
  by_cases zero : D = 0
  · rw [zero];exact dvd_zero _
  obtain ⟨x,hx⟩ := h
  rw [ht] at hx
  have e : 1 = t*(t^2*x-W*t) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 zero)
    linear_combination hx
  rw [ht]
  exact ⟨t^2*x-W*t,by rw [mul_assoc,←e,mul_one]⟩

omit [IsDomain S] in
theorem reduce (pb : r.f b ≠ 0) (hj : j ≤ l)
    (eq : r.p^l*h = y*b^3 + r.p^j*z) :
    r.f b^3 ∣ r.f (r.p^(l-j)) * r.f h - r.f z := by
  have rp : IsRelPrime r.p b := r.prime.irreducible.isRelPrime_iff_not_dvd.mpr (mt (r.ker b).mpr pb)
  have div : r.p^j ∣ y*b^3 := by
    rw [show y*b^3 = r.p^l*h - r.p^j*z by linear_combination -eq]
    exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ hj) _) (dvd_mul_right ..)
  obtain ⟨k,hk⟩ := rp.pow_left.pow_right.dvd_of_dvd_mul_right div
  have t : r.p^(l-j)*h-z=b^3*k := by
    apply mul_left_cancel₀ (pow_ne_zero j r.prime.ne_zero)
    rw [mul_sub,←mul_assoc,←pow_add,Nat.add_sub_of_le hj]
    rw [hk] at eq
    linear_combination eq
  exact ⟨r.f k,by rw [←map_pow,←map_mul,←map_sub,←map_mul,t]⟩

omit [GCDMonoid K] [IsDomain K] in
theorem first_unit (pb : r.f b ≠ 0) (uv : IsUnit v)
    (eq : r.p^l*h = u*a^3-v*b^3) (hl : 0 < l)
    (hi : 0 < i) (ap : a = b*c+r.p^i*d) : IsUnit (r.f c) := by
  have hc : r.f a = r.f b*r.f c := by
    rw [ap,map_add,map_mul,map_mul,r.vanish hi,zero_mul,add_zero]
  have e := congrArg r.f eq
  simp only [map_sub,map_mul,r.vanish hl,map_pow,hc,zero_mul] at e
  have t : r.f c*(r.f u*r.f c^2)=r.f v := by
    apply mul_left_cancel₀ (pow_ne_zero 3 pb)
    linear_combination -e
  exact isUnit_of_dvd_unit ⟨_,t.symm⟩ (uv.map r.f)

#print axioms cube_case
#print axioms reduce
#print axioms first_unit
end Reduction
end ThreeCubesResearch.FX.WildGap
