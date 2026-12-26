import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Lifting a two by two matrix with primitive entries and a prescribed
determinant. The determinant need not be a unit at the given modulus. -/
namespace ThreeCubesResearch.NormLift

def Primitive (m a b c d : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℤ) ∣ m → (p:ℤ) ∣ a → (p:ℤ) ∣ b →
    (p:ℤ) ∣ c → (p:ℤ) ∣ d → False

def sw (m a : ℤ) : ℤ := 1-a^m.natAbs.factorial

theorem sw_value {m : ℤ} (hm : m ≠ 0) {p : ℕ} (hp : p.Prime) (hd : (p:ℤ) ∣ m)
    (a : ℤ) : (sw m a : ZMod p) = if (a:ZMod p)=0 then 1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold sw
  push_cast
  split
  · next h => rw [h,zero_pow (Nat.factorial_pos _).ne',sub_zero]
  · next h =>
    have hpm : p ∣ m.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hpm
    obtain ⟨k,hk⟩ := Nat.dvd_factorial (show 0 < p-1 by have := hp.two_le;omega)
      (show p-1 ≤ m.natAbs by omega)
    rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one h,one_pow,sub_self]

theorem column {a b c d m : ℤ} (hm : m ≠ 0) (h : Primitive m a b c d) :
    ∃ r : ℤ, ∀ p : ℕ, p.Prime → (p:ℤ) ∣ m → (p:ℤ) ∣ a+r*c → (p:ℤ) ∣ b+r*d → False := by
  refine ⟨sw m a*sw m b,?_⟩
  intro p hp hd h1 h2
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
  push_cast at h1 h2
  rw [sw_value hm hp hd,sw_value hm hp hd] at h1 h2
  by_cases ha : (a:ZMod p)=0
  · by_cases hb : (b:ZMod p)=0
    · simp [ha,hb] at h1 h2
      exact h p hp hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ha)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hb)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h1)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h2)
    · simp [hb] at h2
  · simp [ha] at h1

theorem primitive_vector {a b m : ℤ} (hm : m ≠ 0)
    (h : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ m → (p:ℤ) ∣ a → (p:ℤ) ∣ b → False) :
    ∃ x y : ℤ, IsCoprime x y ∧ a ≡ x [ZMOD m] ∧ b ≡ y [ZMOD m] := by
  have hx : ∃ x : ℤ, x≠0 ∧ a ≡ x [ZMOD m] := by
    by_cases ha : a=0
    · exact ⟨m,hm,Int.modEq_iff_dvd.mpr (by simp [ha])⟩
    · exact ⟨a,ha,.refl _⟩
  obtain ⟨x,hx,ha⟩ := hx
  have cp : Primitive x b 0 m 0 := by
    intro p hp hd hb _ hv _
    exact h p hp hv ((dvd_sub_left hd).mp (Int.modEq_iff_dvd.mp (ha.of_dvd hv).symm)) hb
  obtain ⟨r,hr⟩ := column hx cp
  refine ⟨x,b+r*m,Int.isCoprime_iff_gcd_eq_one.mpr ?_,ha,
    Int.modEq_iff_dvd.mpr ⟨r,by ring⟩⟩
  change Nat.Coprime x.natAbs (b+r*m).natAbs
  apply Nat.coprime_of_dvd
  intro p hp hd he
  apply hr p hp _ _ (by simp)
  · exact Int.natAbs_dvd_natAbs.mp (by simpa using hd)
  · exact Int.natAbs_dvd_natAbs.mp (by simpa using he)

theorem determinant {a b c d m g : ℤ} (hm : m ≠ 0) (h : Primitive m a b c d)
    (he : a*d-b*c ≡ g [ZMOD m]) :
    ∃ A B C D : ℤ, A*D-B*C=g ∧ a ≡ A [ZMOD m] ∧ b ≡ B [ZMOD m] ∧
      c ≡ C [ZMOD m] ∧ d ≡ D [ZMOD m] := by
  obtain ⟨r,hr⟩ := column hm h
  obtain ⟨x,y,⟨u,v,huv⟩,hx,hy⟩ := primitive_vector hm hr
  have hxy : x*d-y*c ≡ g [ZMOD m] := by
    apply ((hx.symm.mul_right d).sub (hy.symm.mul_right c)).trans
    rwa [show (a+r*c)*d-(b+r*d)*c=a*d-b*c by ring]
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hxy
  let C := c-m*k*v
  let D := d+m*k*u
  have hc : c ≡ C [ZMOD m] := Int.modEq_iff_dvd.mpr ⟨-k*v,by dsimp [C]; ring⟩
  have hd : d ≡ D [ZMOD m] := Int.modEq_iff_dvd.mpr ⟨k*u,by dsimp [D]; ring⟩
  refine ⟨x-r*C,y-r*D,C,D,?_,?_,?_,hc,hd⟩
  · dsimp [C,D]
    linear_combination m*k*huv-hk
  · simpa using hx.sub (hc.mul_left r)
  · simpa using hy.sub (hd.mul_left r)

#print axioms determinant

end ThreeCubesResearch.NormLift
