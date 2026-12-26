import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Arithmetic of the minimum law on pair-sum planes. The good-reduction
filtrations and valuation calculations enter through explicit hypotheses. -/
namespace ThreeCubesResearch.Dec26Endpoint63PairSum

variable {G : Type*} [AddCommGroup G]

theorem gcd_mem (U : AddSubgroup G) (P : G) (i k : ℕ) :
    Nat.gcd i k • P ∈ U ↔ i • P ∈ U ∧ k • P ∈ U := by
  constructor
  · intro h
    have haux (m : ℕ) (hdiv : Nat.gcd i k ∣ m) : m • P ∈ U := by
      obtain ⟨b,hb⟩ := hdiv
      rw [hb,mul_comm,mul_smul]
      exact U.nsmul_mem h b
    exact ⟨haux i (Nat.gcd_dvd_left i k), haux k (Nat.gcd_dvd_right i k)⟩
  · rintro ⟨hi,hk⟩
    rw [← natCast_zsmul, Nat.gcd_eq_gcd_ab, add_smul,
      mul_comm (i:ℤ),mul_comm (k:ℤ),mul_smul,mul_smul,natCast_zsmul,natCast_zsmul]
    exact U.add_mem (U.zsmul_mem hi _) (U.zsmul_mem hk _)

/-- Measured in a common integral unit of valuation, all formal depth
thresholds are attained precisely by membership in subgroups. -/
def Filtered (P : G) (a : ℕ → ℕ) : Prop :=
  ∀ v : ℕ, ∃ U : AddSubgroup G, ∀ i : ℕ, 0<i → (v ≤ a i ↔ i • P ∈ U)

theorem depth_gcd {P : G} {a : ℕ → ℕ} (ha : Filtered P a)
    {i k : ℕ} (hi : 0<i) (hk : 0<k) :
    a (Nat.gcd i k) = min (a i) (a k) := by
  have hh (v : ℕ) : v ≤ a (Nat.gcd i k) ↔ v ≤ min (a i) (a k) := by
    obtain ⟨U,hu⟩ := ha v
    rw [hu _ (Nat.gcd_pos_of_pos_left _ hi),le_min_iff,hu _ hi,hu _ hk,gcd_mem]
  exact le_antisymm ((hh _).mp le_rfl) ((hh _).mpr le_rfl)

/-- The auxiliary index d is one in the general case and two when
the starting point lies in the exceptional order-two residue class. -/
theorem exponent_gcd {P : G} {a : ℕ → ℕ} (ha : Filtered P a)
    (d c : ℕ) {F : ℕ → ℕ} (hf : Monotone F)
    {e : ℕ → ℕ} (he : ∀ j, 0<j → e j=c + if d ∣ j then F (a j) else 0)
    {i k : ℕ} (hi : 0<i) (hk : 0<k) :
    e (Nat.gcd i k) = min (e i) (e k) := by
  rw [he _ (Nat.gcd_pos_of_pos_left _ hi), he _ hi, he _ hk,
    depth_gcd ha hi hk, hf.map_min]
  simp only [Nat.dvd_gcd_iff]
  split_ifs <;> omega

def Local (P : G) (D : ℕ → ℕ) (p : ℕ) : Prop :=
  ∃ (a F : ℕ → ℕ) (c d : ℕ), Filtered P a ∧ Monotone F ∧
    ∀ j, 0<j → (D j).factorization p = c + if d ∣ j then F (a j) else 0

theorem strong_divisibility {P : G} {D : ℕ → ℕ}
    (hD : ∀ j, 0<j → D j ≠ 0)
    (h : ∀ p, p.Prime → Local P D p) {i k : ℕ} (hi : 0<i) (hk : 0<k) :
    D (Nat.gcd i k) = Nat.gcd (D i) (D k) := by
  apply Nat.factorization_inj (hD _ (Nat.gcd_pos_of_pos_left _ hi))
    (show Nat.gcd (D i) (D k) ≠ 0 from
      (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (hD i hi))).ne')
  ext p
  by_cases hp : p.Prime
  · obtain ⟨a,F,c,d,ha,hf,he⟩ := h p hp
    rw [Nat.factorization_gcd (hD i hi) (hD k hk)]
    exact exponent_gcd ha d c hf (e:=fun j => (D j).factorization p) he hi hk
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- If the p-exponent follows one of the two filtration laws on every
plane, changing planes at each step still cannot reduce it. -/
theorem monotone_steps (v : ℕ → ℕ)
    (step : ∀ t, ∃ (a F : ℕ → ℕ) (P : G) (d c m : ℕ),
      Filtered P a ∧ Monotone F ∧ 0<m ∧
      v t=c + (if d ∣ 1 then F (a 1) else 0) ∧
      v (t+1)=c + (if d ∣ m then F (a m) else 0)) : Monotone v := by
  apply monotone_nat_of_le_succ
  intro t
  obtain ⟨a,F,P,d,c,m,ha,hf,hm,h0,h1⟩ := step t
  rw [h0,h1]
  have he := exponent_gcd ha d c hf
    (e:=fun j => c + if d ∣ j then F (a j) else 0)
    (fun _ _ => rfl) (show (0:ℕ)<1 by decide) hm
  rw [Nat.gcd_one_left] at he
  exact min_eq_left_iff.mp he.symm

end ThreeCubesResearch.Dec26Endpoint63PairSum

#print axioms ThreeCubesResearch.Dec26Endpoint63PairSum.gcd_mem
#print axioms ThreeCubesResearch.Dec26Endpoint63PairSum.depth_gcd
#print axioms ThreeCubesResearch.Dec26Endpoint63PairSum.exponent_gcd
#print axioms ThreeCubesResearch.Dec26Endpoint63PairSum.strong_divisibility
#print axioms ThreeCubesResearch.Dec26Endpoint63PairSum.monotone_steps
