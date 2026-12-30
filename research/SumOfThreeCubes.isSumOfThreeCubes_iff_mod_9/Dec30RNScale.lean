import Dec30RNAvoid

/-! A uniform length threshold for the short-divisor estimates. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}

variable {w : K.Plan} {v : Trip ℤ}

variable {X Y : ℕ}

def stretch (q : ℕ) := (loss q)^2

theorem stretch_big (hq : 0 < q) :
    q.divisors.card ≤ stretch q ∧ 48^q.primeFactors.card ≤ stretch q := by
  have t : 0 < q.divisors.card := card_pos.mpr ⟨q,Nat.mem_divisors.mpr ⟨dvd_refl _,hq.ne'⟩⟩
  rw [stretch,loss,mul_pow,←pow_mul,mul_comm q.primeFactors.card, pow_mul]
  exact ⟨(Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans (Nat.le_mul_of_pos_right _ (by positivity)),
    (Nat.pow_le_pow_left (by decide : (48:ℕ) ≤ 24^2) _).trans
      (Nat.le_mul_of_pos_left _ (by positivity))⟩

theorem stretch_pos (hq : 0 < q) : 0 < stretch q :=
  lt_of_lt_of_le (by positivity) (stretch_big hq).2

def scale (q X : ℕ) : Prop := (stretch q)^8 ≤ X ∧ q ≤ X^6

theorem control (hq : 0 < q) (e : scale q X) (s : g^2 ≤ X)
    (gp : 0 < g) (dq : d ∣ q) (hy : Y=2*(X/g)+1) :
    1 < Y ∧ (48^d.primeFactors.card)^4 ≤ Y ∧ d ≤ Y^12 := by
  have k : g ≤ X/g := (Nat.le_div_iff_mul_le gp).mpr (by rwa [←sq])
  have j : X ≤ Y^2 := by
    apply le_trans (b:=(X/g+1)*g)
    · exact (Nat.lt_mul_div_succ X gp).le.trans_eq (mul_comm _ _)
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨by omega,?_,?_⟩
  · have a := (Nat.pow_le_pow_right (by decide : (0:ℕ)<48)
      (card_le_card (Nat.primeFactors_mono dq hq.ne'))).trans (stretch_big hq).2
    by_contra! z
    have r := Nat.pow_lt_pow_left z (by decide : (2:ℕ) ≠ 0)
    rw [←pow_mul] at r
    exact r.not_ge ((Nat.pow_le_pow_left a 8).trans (e.1.trans j))
  exact ((Nat.le_of_dvd hq dq).trans e.2).trans
    ((Nat.pow_le_pow_left j 6).trans_eq (pow_mul Y 2 6).symm)

#print axioms control
#print axioms stretch_big

end
end ThreeCubesResearch.RN
