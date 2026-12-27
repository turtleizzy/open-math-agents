import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! An arbitrary finite list of divisors away from three and seven can be
imposed on the parameter, preserving prescribed residues modulo 63. -/
namespace ThreeCubesResearch.ReciprocalPlane.Turn

def SmoothAt (L : ℕ) (k : ℤ) : Prop :=
  40∣k ∧ ∀ p : ℕ, p.Prime → p≤L → p≠3 → p≠7 → (k:ZMod p)=0

private theorem multiplier (L : ℕ) : ∃ b : ℕ, 0<b ∧ 40∣b ∧ b≡1 [MOD 63] ∧
    ∀ p : ℕ, p.Prime → p≤L → p≠3 → p≠7 → p∣b := by
  have ht := (Nat.totient_pos.mpr (by decide : 0<63)).ne'
  induction L with
  | zero =>
    refine ⟨40^Nat.totient 63,pow_pos (by decide) _,dvd_pow_self 40 ht,
      Nat.ModEq.pow_totient (by decide),?_⟩
    intro p hp h
    have := hp.two_le
    omega
  | succ L ih =>
    obtain ⟨b,hb,h40,he,hP⟩ := ih
    by_cases h : (L+1).Prime ∧ L+1≠3 ∧ L+1≠7
    · obtain ⟨pr,h3,h7⟩ := h
      have hc : (L+1).Coprime 63 :=
        (Nat.coprime_mul_iff_right (m:=3^2) (n:=7)).mpr ⟨((Nat.coprime_primes pr
          (by decide : Nat.Prime 3)).mpr h3).pow_right 2,
          (Nat.coprime_primes pr (by decide : Nat.Prime 7)).mpr h7⟩
      refine ⟨b*(L+1)^Nat.totient 63,Nat.mul_pos hb (pow_pos (Nat.succ_pos L) _),
        dvd_mul_of_dvd_left h40 _,by simpa using he.mul (Nat.ModEq.pow_totient hc),?_⟩
      intro p hp hl hp3 hp7
      rcases hl.eq_or_lt with e|e
      · subst p
        exact dvd_mul_of_dvd_right (dvd_pow_self _ ht) _
      · exact dvd_mul_of_dvd_left (hP p hp (by omega) hp3 hp7) _
    · refine ⟨b,hb,h40,he,?_⟩
      intro p hp hl hp3 hp7
      have hn : p≠L+1 := by intro ee;subst p;exact h ⟨hp,hp3,hp7⟩
      exact hP p hp (by omega) hp3 hp7

theorem progression (L M u : ℕ) : ∃ b : ℤ, (M:ℤ)<b ∧ SmoothAt L b ∧
    (b:ZMod 9)=u ∧ (b:ZMod 7)=u := by
  obtain ⟨a,ha,h40,he,hP⟩ := multiplier L
  let b := (u+63*(M+1))*a
  have hb : M<b := lt_of_lt_of_le (by omega : M<u+63*(M+1)) (Nat.le_mul_of_pos_right _ ha)
  have hb' : b ≡ u [MOD 63] := by
    have hu : u+63*(M+1) ≡ u [MOD 63] := by simp [Nat.ModEq]
    simpa only [mul_one] using hu.mul he
  refine ⟨b,by exact_mod_cast hb,⟨?_,?_⟩,?_,?_⟩
  · have h : 40∣b := dvd_mul_of_dvd_right h40 _
    exact_mod_cast h
  · intro p hp hl h3 h7
    rw [Int.cast_natCast,ZMod.natCast_eq_zero_iff]
    exact dvd_mul_of_dvd_right (hP p hp hl h3 h7) _
  · rw [Int.cast_natCast,ZMod.natCast_eq_natCast_iff]
    exact hb'.of_dvd (by decide)
  · rw [Int.cast_natCast,ZMod.natCast_eq_natCast_iff]
    exact hb'.of_dvd (by decide)

#print axioms progression
end ThreeCubesResearch.ReciprocalPlane.Turn
