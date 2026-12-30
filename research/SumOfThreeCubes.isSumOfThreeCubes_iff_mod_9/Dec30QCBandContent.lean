import Dec30QCBandTwo

/-! Cancelling an arbitrary integer content yields another observable at a controlled divisor of the modulus. -/
namespace ThreeCubesResearch.QC

namespace Band
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter
variable {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem cancel (hq : 0 < q) (mn : m ≠ 0) :
    ∃ d : ℕ, d ∣ q ∧ (q:ℤ) ≤ d*|m| ∧ ∀ x : ℤ, (q:ℤ) ∣ m*x → (d:ℤ) ∣ x := by
  let g := q.gcd m.natAbs
  have pos : 0 < g := Nat.gcd_pos_of_pos_left _ hq
  have l : g ≤ m.natAbs := Nat.gcd_le_right _ (Int.natAbs_pos.mpr mn)
  obtain ⟨d,e⟩ : g ∣ q := Nat.gcd_dvd_left ..
  refine ⟨d,by rw [e];exact dvd_mul_left ..,?_,?_⟩
  · have h : q ≤ d*m.natAbs := by rw [e,mul_comm];exact Nat.mul_le_mul_left _ l
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  intro x u
  rw [Int.natCast_dvd,Int.natAbs_mul,← Nat.dvd_gcd_mul_iff_dvd_mul] at u
  change q ∣ g*x.natAbs at u
  rw [e] at u
  exact Int.natCast_dvd.mpr ((Nat.mul_dvd_mul_iff_left pos).mp u)

theorem track (u : Seven.parallel q v U) : Track q 1 v U := by
  obtain ⟨x,y⟩ := u
  have t : Near q 1 v (x • Grad U) :=
    Near.of_dvd fun i => by rw [pow_one]; exact y i
  have h := t.crossL (Grad U)
  rw [cross_smul,diag,smul_zero] at h
  exact h

theorem strip (row : Row n T) (hq : 0 < q) (u : Seven.parallel q (m • W) (T q))
    (mn : m ≠ 0) :
    ∃ d : ℕ, d ∣ q ∧ (q:ℤ) ≤ d*|m| ∧ Seven.parallel d (n • W) (T d) := by
  obtain ⟨d,e,b,t⟩ := cancel hq mn
  have g : Track d 1 W (T q) := by
    apply Near.of_dvd
    intro i
    have h := Near.dvd (track u) i
    rw [pow_one,cross_smul,Pi.zero_apply,sub_zero,Pi.smul_apply,smul_eq_mul] at h
    rw [pow_one,Pi.zero_apply,sub_zero]
    exact t _ h
  have y : cube (T q) ≡ n [ZMOD (d:ℤ)^1] := by
    rw [pow_one]
    exact (Int.modEq_iff_dvd.mpr ((Int.ofNat_dvd.mpr e).trans
      ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans (row.precise q hq)))).symm
  have w := g.parallel y
  rw [pow_one] at w
  exact ⟨d,e,b,align w (dvd_refl _) (row.compatible _ _ (Nat.pos_of_dvd_of_pos e hq) hq e)⟩

#print axioms cancel
#print axioms track
#print axioms strip
end
end Band

end ThreeCubesResearch.QC
