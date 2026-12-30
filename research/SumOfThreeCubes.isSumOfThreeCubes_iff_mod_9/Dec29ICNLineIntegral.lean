import Dec29ICNLineLift
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas

/-! Fixed denominators of the unbounded variables in the lifted chart. -/

namespace ThreeCubesResearch.ICN.Line

set_option maxHeartbeats 600000

private theorem den_scale (x : ℚ) (k v : ℤ) (h : k * x = v) :
    (x.den : ℤ) ∣ k := by
  apply (Rat.isCoprime_num_den x).symm.dvd_of_dvd_mul_left
  refine ⟨v,?_⟩
  have h' : (x.num : ℚ) * k = (x.den : ℚ) * v := by
    rw [← Rat.den_mul_eq_num]
    linear_combination (x.den : ℚ)*h
  exact_mod_cast h'

private theorem int_scale (x : ℚ) (k : ℤ) (h : (x.den : ℤ) ∣ k) :
    ∃ a : ℤ, k * x = a := by
  obtain ⟨m,rfl⟩ := h
  refine ⟨x.num*m,?_⟩
  push_cast
  rw [← Rat.den_mul_eq_num]
  ring

private theorem den_gcd (u d : ℤ) (h : IsCoprime u d) :
    IsCoprime (d-u) ((2*u-d)*(2*d-u)^2) := by
  obtain ⟨a,b,h⟩ := h
  apply IsCoprime.mul_right
  · refine ⟨a+2*b,a+b,?_⟩
    linear_combination h
  · apply IsCoprime.pow_right
    refine ⟨-2*a-b,a+b,?_⟩
    linear_combination h

theorem lift_z {s z l : ℚ} {a c n : ℤ}
    (ha : (2-l)*s = a) (hc : (1-l)*z = c)
    (hz : (2*l-1)*z^3 = (2-l)*s^3 - (n:ℚ)*(1+l)) :
    ∃ Z : ℤ, z = Z := by
  let u := l.num
  let d : ℤ := l.den
  have hl : (u:ℚ) = (d:ℚ)*l := by
    simp [u,d]
  have h₁ : (z.den : ℤ) ∣ d-u := by
    apply den_scale z (d-u) (d*c)
    push_cast
    rw [hl]
    linear_combination (d:ℚ)*hc
  have h₂ : (z.den : ℤ)^3 ∣ (2*u-d)*(2*d-u)^2 := by
    have hp := den_scale (z^3) ((2*u-d)*(2*d-u)^2)
      (d^3*a^3-n*(d+u)*(2*d-u)^2) (by
        push_cast
        rw [hl,← ha]
        linear_combination (d:ℚ)^3*(2-l)^2*hz)
    simpa [Rat.den_pow] using hp
  have hu := ((den_gcd u d (Rat.isCoprime_num_den l)).of_isCoprime_of_dvd_left h₁).pow_left
    (m := 3) |>.isUnit_of_dvd h₂
  have h₃ : (z.den : ℤ) ∣ 1 := by
    apply (Int.pow_dvd_pow_iff (n:=3) (by decide)).mp
    rw [one_pow]
    exact hu.dvd
  simpa using int_scale z 1 h₃

theorem lift_s {s z l d : ℚ} {a b n : ℤ}
    (ha : (2-l)*s = a) (hb : l*d = b) (hz : ∃ Z : ℤ, z = Z)
    (hs : 4*(n:ℚ) = -s^3 + 9*s*d^2 + 4*z^3) :
    ∃ S : ℤ, 2*s = S := by
  obtain ⟨Z,rfl⟩ := hz
  let u := l.num
  let q : ℤ := l.den
  let t : ℤ := s.den
  have hl : (u:ℚ) = (q:ℚ)*l := by
    simp [u,q]
  have ht : (t:ℚ)*s = s.num := by
    simp [t]
  have h₁ : t ∣ 2*q-u := by
    apply den_scale s (2*q-u) (q*a)
    push_cast
    rw [hl]
    linear_combination (q:ℚ)*ha
  have h₂ : t^3 ∣ t*u^2 := by
    have hp := den_scale (s^3) (t*u^2)
      (9*s.num*(q*b)^2+4*t*u^2*(Z^3-n)) (by
        push_cast
        rw [hl,← ht,← hb]
        linear_combination (t:ℚ)*(q:ℚ)^2*l^2*hs)
    simpa [Rat.den_pow,t] using hp
  have h₃ : t ∣ u := by
    have ht0 : t ≠ 0 := by unfold t; exact_mod_cast s.den_ne_zero
    apply (Int.pow_dvd_pow_iff (n:=2) (by decide)).mp
    apply (mul_dvd_mul_iff_left ht0).mp
    simpa [pow_succ',mul_assoc] using h₂
  have h₄ : t ∣ 2*q := by simpa using dvd_add h₁ h₃
  exact int_scale s 2 (((Rat.isCoprime_num_den l).of_isCoprime_of_dvd_left h₃).dvd_of_dvd_mul_right h₄)

theorem lift_integral {x y z l : ℚ} {a b c n : ℤ}
    (ha : x+y-l*x = a) (hb : x+y-l*y = b) (hc : (1-l)*z = c)
    (he : l*total x y z = 3*x*y*(x+y)) (hn : level x y z = n) :
    (∃ S : ℤ, 2*(x+y) = S) ∧ (∃ Z : ℤ, z = Z) ∧
      (l.den:ℤ)^3 ∣ 8*n ∧ (∃ D : ℤ, l*(x-y) = D) := by
  have hs : (2-l)*(x+y) = ((a+b:ℤ):ℚ) := by
    push_cast
    linear_combination ha+hb
  have hd : l*(x-y) = ((b-a:ℤ):ℚ) := by
    push_cast
    linear_combination hb-ha
  have hz := lift_z (n:=n) hs hc (hn ▸ (lift_relations he).2.2.1)
  have hS := lift_s (n:=n) hs hd hz (hn ▸ (lift_level x y z).2)
  refine ⟨hS,hz,?_,b-a,hd⟩
  obtain ⟨S,hS⟩ := hS
  obtain ⟨Z,hZ⟩ := hz
  have e := den_scale (l^3) (8*n) (level (S-2*a) (S-2*b) (2*Z-2*c)) (by
    unfold level at hn ⊢
    push_cast
    rw [← hS,← hZ,← ha,← hb,← hc,← hn]
    ring)
  simpa [Rat.den_pow] using e

theorem lift_growth {x y z l : ℚ} {S D n : ℤ}
    (hs : 2*(x+y) = S) (hd : l*(x-y) = D)
    (he : l*total x y z = 3*x*y*(x+y)) (hn : level x y z = n) :
    S ∣ 32*n*l.num^3 := by
  let q : ℤ := l.den
  let u := l.num
  have hl : (u:ℚ) = (q:ℚ)*l := by simp [u,q]
  have h : (32:ℚ)*n*(u:ℚ)^3 = (S:ℚ)*
      (12*(q:ℚ)^2*(2*(u:ℚ)-q)*D^2-(2*(u:ℚ)-3*q)*u^2*S^2) := by
    rw [← hs, ← hd, hl, ← hn]
    linear_combination 8*(q:ℚ)^3*(lift_relations he).2.2.2.2
  refine ⟨12*q^2*(2*u-q)*D^2-(2*u-3*q)*u^2*S^2,?_⟩
  exact_mod_cast h

#print axioms lift_growth
#print axioms lift_integral
#print axioms lift_z
#print axioms lift_s

end ThreeCubesResearch.ICN.Line
