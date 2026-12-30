import Mathlib

/-! A difference of positive coprime odd prime powers cannot be supported only at two and three. -/
namespace ThreeCubesResearch.IX.Level

open Finset
variable {a b q m : ℕ}

def Smooth (m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → p=2 ∨ p=3

lemma Smooth.factor (h : Smooth m) (h' : a ∣ m) : Smooth a :=
  fun p hp hd => h p hp (hd.trans h')

lemma Smooth.small (h : Smooth m) (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) : m=1 := by
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  rcases h p hp hd with rfl|rfl
  · exact h2 hd
  exact h3 hd

lemma Smooth.small' (h : Smooth m) (h2 : ¬ 2 ∣ m) (h9 : ¬ 9 ∣ m) : m≤3 := by
  by_cases h3 : 3 ∣ m
  · obtain ⟨k,rfl⟩ := h3
    have hk : Smooth k := h.factor (dvd_mul_left k 3)
    have he := hk.small (by omega) (by omega)
    omega
  rw [h.small h2 h3];decide

lemma not_common (hab : a.Coprime b) (p : ℕ) (hp : p.Prime) (ha : p ∣ a) (hb : p ∣ b) :
    False :=
  hp.ne_one ((hab.of_dvd_left ha).eq_one_of_dvd hb)

def geom (a b q : ℕ) := ∑ i ∈ range q, a^i*b^(q-1-i)

lemma not_dvd_geom (hab : a.Coprime b) {p : ℕ} [Fact p.Prime]
    (h : ∀ u : ZMod p, u^q=u) (hq : ¬ p ∣ q) : ¬ p ∣ geom a b q := by
  intro hd
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp only [geom,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] at he
  have hmul := geom_sum₂_mul (a:ZMod p) b q
  rw [he,zero_mul,h,h] at hmul
  have h' := sub_eq_zero.mp hmul.symm
  have hb : (b:ZMod p) ≠ 0 := by
    intro hb
    exact not_common hab p Fact.out ((ZMod.natCast_eq_zero_iff _ _).mp (h'.trans hb))
        ((ZMod.natCast_eq_zero_iff _ _).mp hb)
  rw [h',geom_sum₂_self] at he
  exact mul_ne_zero (mt (ZMod.natCast_eq_zero_iff q p).mp hq) (pow_ne_zero _ hb) he

lemma cubic (hab : a.Coprime b) : ¬9 ∣ geom a b 3 := by
  intro hd
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have h : ∀ x y : ZMod 9, y^2+x*y+x^2=0 → 3*x=0 ∧ 3*y=0 := by decide
  have h' : (b:ZMod 9)^2+a*b+a^2=0 := by
    simpa [geom,sum_range_succ] using he
  obtain ⟨ha,hb⟩ := h _ _ h'
  have h3 (x : ℕ) (hx : 3*(x:ZMod 9)=0) : 3 ∣ x := by
    have : 9 ∣ 3*x := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hx)
    omega
  exact not_common hab 3 Nat.prime_three (h3 a ha) (h3 b hb)

theorem odd_difference (hqp : q.Prime) (hq : Odd q)
    (hab : a.Coprime b) (hb : 0 < b) (hlt : b < a) :
    ¬ Smooth (a^q-b^q) := by
  intro h
  have h1 : Smooth (geom a b q) :=
    h.factor ⟨a-b,(geom_sum₂_mul_of_ge hlt.le q).symm⟩
  have h2 : ¬2 ∣ geom a b q := by
    apply not_dvd_geom hab _ hq.not_two_dvd_nat
    intro u
    rcases (show ∀ z : ZMod 2, z=0 ∨ z=1 by decide) u with rfl|rfl <;> simp [hqp.ne_zero]
  have h9 : ¬9 ∣ geom a b q := by
    by_cases e : q=3
    · rw [e]; exact cubic hab
    apply mt (dvd_trans (by decide : 3 ∣ 9))
    apply not_dvd_geom hab _ (mt (hqp.dvd_iff_eq (show 3≠1 by decide)).mp e)
    intro u
    rcases (show ∀ z : ZMod 3, z=0 ∨ z=1 ∨ z= -1 by decide) u with rfl|rfl|rfl
    · simp [hqp.ne_zero]
    · rw [one_pow]
    rw [hq.neg_pow,one_pow]
  have h3 : 3 < geom a b q := by
    have hi : q-1 ∈ range q := mem_range.mpr (by have := hqp.two_le;omega)
    have hv : 2 ≤ q-1 := by have := hqp.two_le;have := hq.not_two_dvd_nat;omega
    have ha : 2 ≤ a := by omega
    calc
      3 < a^2 := by nlinarith
      _ ≤ a^(q-1) := Nat.pow_le_pow_right (by omega) hv
      _ = a^(q-1)*b^(q-1-(q-1)) := by simp
      _ ≤ geom a b q := single_le_sum (f:=fun i => a^i*b^(q-1-i)) (fun _ _ => by omega) hi
  exact h3.not_ge (h1.small' h2 h9)

#print axioms cubic
#print axioms odd_difference

end ThreeCubesResearch.IX.Level
