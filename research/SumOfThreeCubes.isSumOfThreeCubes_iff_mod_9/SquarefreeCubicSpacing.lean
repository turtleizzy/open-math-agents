import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! # Counting primitive slopes in one congruence class

Two distinct fractions in lowest terms with denominators at most `2 * X` and
the same projective residue modulo `m` are separated by at least `m / (4 * X²)`.
We count them with integer division, so the estimate also holds for very large moduli.
-/

namespace ThreeCubesResearch.SquarefreeCubicSpacing

open Finset

def box (X : ℕ) : Finset (ℕ × ℕ) := Ico X (2 * X) ×ˢ Ico X (2 * X)

def bin (X m : ℕ) (a : ℕ × ℕ) : ℕ := (4 * X ^ 2 * a.1) / (m * a.2)

private theorem cross_lt {K m a b c d : ℕ} (hK : 0 < K) (hm : 0 < m)
    (hb : 0 < b) (hd : 0 < d) (hbd : b * d ≤ K)
    (he : K * a / (m * b) = K * c / (m * d)) : a * d < c * b + m := by
  let q := K * a / (m * b)
  have hl : K * a < (q + 1) * (m * b) :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos hm hb)).mp (Nat.lt_succ_self _)
  have hr : q * (m * d) ≤ K * c := by
    dsimp [q]
    rw [he]
    exact Nat.div_mul_le_self _ _
  apply (Nat.mul_lt_mul_left hK).mp
  calc
    K * (a * d) = (K * a) * d := by ring
    _ < ((q + 1) * (m * b)) * d := Nat.mul_lt_mul_of_pos_right hl hd
    _ = (q * (m * d)) * b + m * (b * d) := by ring
    _ ≤ (K * c) * b + m * K :=
      Nat.add_le_add (Nat.mul_le_mul_right b hr) (Nat.mul_le_mul_left m hbd)
    _ = K * (c * b + m) := by ring

private theorem congruent_close {m a b : ℕ} (hc : a ≡ b [MOD m])
    (hab : a < b + m) (hba : b < a + m) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have := Nat.le_of_dvd (by omega : 0 < b - a) hc.dvd'
    omega
  · exact h
  · have := Nat.le_of_dvd (by omega : 0 < a - b) hc.symm.dvd'
    omega

private theorem primitive_eq {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hab : a.Coprime b) (hcd : c.Coprime d) (he : a * d = c * b) :
    (a, b) = (c, d) := by
  have h₁ : b ∣ d := hab.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left _ _)
  have h₂ : d ∣ b := hcd.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left _ _)
  obtain rfl := Nat.dvd_antisymm h₁ h₂
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hb he) rfl

def rectangle (X Y : ℕ) : Finset (ℕ × ℕ) := Ico X (2 * X) ×ˢ Ico Y (2 * Y)

theorem count_rectangle (X Y m : ℕ) (hY : 0 < Y) (hm : 0 < m) (r : ZMod m) :
    ((rectangle X Y).filter fun a => a.1.Coprime a.2 ∧ (a.1 : ZMod m) = r * a.2).card ≤
        8 * X * Y / m + 1 := by
  classical
  rw [← card_range (8 * X * Y / m + 1)]
  apply card_le_card_of_injOn (bin Y m)
  · intro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp h).1
    obtain ⟨_, ha⟩ := mem_Ico.mp ha
    obtain ⟨hb, _⟩ := mem_Ico.mp hb
    have hbp : 0 < b := hY.trans_le hb
    have hab : Y * a ≤ (2 * X) * b := by
      simpa only [Nat.mul_comm Y a] using Nat.mul_le_mul ha.le hb
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le hm).mpr
    apply (Nat.le_of_mul_le_mul_right · hbp)
    calc
      (bin Y m (a, b) * m) * b = (4 * Y ^ 2 * a / (m * b)) * (m * b) := by simp [bin, mul_assoc]
      _ ≤ 4 * Y ^ 2 * a := Nat.div_mul_le_self _ _
      _ = (4 * Y) * (Y * a) := by ring
      _ ≤ (4 * Y) * (2 * X * b) := Nat.mul_le_mul_left _ hab
      _ = 8 * X * Y * b := by ring
  · intro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
    obtain ⟨hab, cop₁, root₁⟩ := mem_filter.mp hab
    obtain ⟨hcd, cop₂, root₂⟩ := mem_filter.mp hcd
    obtain ⟨hb₁, hb₂⟩ := mem_Ico.mp (mem_product.mp hab).2
    obtain ⟨hd₁, hd₂⟩ := mem_Ico.mp (mem_product.mp hcd).2
    have hb : 0 < b := hY.trans_le hb₁
    have hd : 0 < d := hY.trans_le hd₁
    have bound : b * d ≤ 4 * Y ^ 2 := calc
      _ ≤ (2 * Y) * (2 * Y) := Nat.mul_le_mul hb₂.le hd₂.le
      _ = _ := by ring
    have hmde : a * d ≡ c * b [MOD m] := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      change (a : ZMod m) = r * b at root₁
      change (c : ZMod m) = r * d at root₂
      push_cast
      rw [root₁, root₂]
      ring
    have hK : 0 < 4 * Y ^ 2 := by positivity
    exact primitive_eq hb hd cop₁ cop₂ (congruent_close hmde
      (cross_lt hK hm hb hd bound he)
      (cross_lt hK hm hd hb (Nat.mul_comm b d ▸ bound) he.symm))

theorem count_class (X m : ℕ) (hX : 0 < X) (hm : 0 < m) (r : ZMod m) :
    ((box X).filter fun a => a.1.Coprime a.2 ∧ (a.1 : ZMod m) = r * a.2).card ≤
        8 * X ^ 2 / m + 1 := by
  simpa only [box, rectangle, pow_two, Nat.mul_assoc] using count_rectangle X X m hX hm r

#print axioms count_rectangle
#print axioms count_class

end ThreeCubesResearch.SquarefreeCubicSpacing
