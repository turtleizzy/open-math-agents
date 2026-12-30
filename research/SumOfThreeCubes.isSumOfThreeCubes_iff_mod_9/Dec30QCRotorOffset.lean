import Dec30QCRotorLogs

/-! Nonnegative linear combinations approximate every sufficiently large target. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


omit ρ in
theorem step_down {d : ℝ} (a : ℝ) (hd : 0 < d) :
    0 ≤ a - (⌊a/d⌋ : ℝ)*d ∧ a - (⌊a/d⌋ : ℝ)*d < d := by
  have h := (le_div_iff₀ hd).mp (Int.floor_le (a/d))
  have k := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (a/d))
  constructor <;> linarith

theorem Base.offset (P : Base) {i j : I} (h : i ≠ j) (he : 0 < ε) :
    ∃ A : ℝ, ∀ a : ℝ, A ≤ a →
      ∃ u v : ℕ, |u * P.r i + v * P.r j - a| < ε := by
  obtain ⟨m,n,hp,hs⟩ := P.combination h he
  let d : ℝ := m * P.r i + n * P.r j
  let D := P.r i + P.r j
  let L : ℤ := ⌊D/d⌋
  let K : ℤ := L * (|m|+|n|)
  have hD : 0 < D := add_pos (P.r_pos _) (P.r_pos _)
  refine ⟨(K:ℝ)*D, fun a ha => ?_⟩
  let N : ℤ := ⌊a/D⌋
  have hK : K ≤ N := Int.le_floor.mpr ((le_div_iff₀ hD).mpr ha)
  let z := a - (N:ℝ)*D
  have hz : 0 ≤ z ∧ z < D := step_down _ hD
  let l : ℤ := ⌊z/d⌋
  have hl : 0 ≤ l := Int.floor_nonneg.mpr (div_nonneg hz.1 hp.le)
  have hu : l ≤ L := Int.floor_mono (div_le_div_of_nonneg_right hz.2.le hp.le)
  have pos (q : ℤ) (hq : |q| ≤ |m|+|n|) : 0 ≤ N + l*q := by
    have h1 := mul_le_mul hq hu hl (add_nonneg (abs_nonneg m) (abs_nonneg n))
    have h2 := mul_le_mul_of_nonneg_right (neg_le_abs q) hl
    dsimp [K] at hK
    nlinarith
  have h1 := pos m (le_add_of_nonneg_right (abs_nonneg n))
  have h2 := pos n (le_add_of_nonneg_left (abs_nonneg m))
  refine ⟨(N+l*m).toNat,(N+l*n).toNat,?_⟩
  have hu' := step_down z hp
  change 0 ≤ z - (l:ℝ)*d ∧ z - (l:ℝ)*d < d at hu'
  rw [show (((N+l*m).toNat : ℕ) : ℝ) = (↑(N+l*m) : ℝ) by exact_mod_cast Int.toNat_of_nonneg h1,
    show (((N+l*n).toNat : ℕ) : ℝ) = (↑(N+l*n) : ℝ) by exact_mod_cast Int.toNat_of_nonneg h2]
  push_cast
  dsimp [z,D,d] at hu'
  rw [abs_lt]
  constructor <;> linarith

#print axioms Base.offset

end
end Rotor

end ThreeCubesResearch.QC
