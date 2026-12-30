import Dec30LFProfile

/-! A finite scalar test equivalent to a critical row. Density remains a hypothesis for the original theorem. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

open RootBarrier SumOfThreeCubes

theorem Profile.lifts (h : Profile n C T) (q : ℕ) (p : 0 < q) :
    ∃ Y : Vec, red q Y = T q ∧ (q:ℤ)^2 ∣ cube Y-n ∧
      (C.natAbs < q → sz Y^3 ≤ 8*(8*C+1)*(q:ℤ)^4) := by
  by_cases s : C.natAbs < q
  · let : NeZero q := ⟨p.ne'⟩
    have u : (1:ℤ) ≤ q := by exact_mod_cast p
    have b : C ≤ (q:ℤ)^2 := (show C ≤ (q:ℤ) by omega).trans
      (le_self_pow₀ u (by decide))
    obtain ⟨Y,c,k,l⟩ := (h.test q).recover (h.level q p) (h.small q p) h.pos b
    exact ⟨Y,(red_eq c).trans (h.reduce q q p dvd_rfl p),k,fun _ => l⟩
  have t := pow_pos p 2
  refine ⟨T (q^2),h.reduce _ _ p (dvd_pow_self _ (by decide)) t,?_,fun v => (s v).elim⟩
  have d := h.level (q^2) t
  rw [Nat.cast_pow] at d
  rw [←neg_sub]
  exact dvd_neg.mpr d

theorem Profile.critical (h : Profile n C T) : Critical n := by
  let S (q : ℕ) : Vec := if p : 0 < q then Classical.choose (h.lifts q p) else 0
  have f (q : ℕ) (p : 0 < q) : red q (S q) = T q ∧ (q:ℤ)^2 ∣ cube (S q)-n ∧
      (C.natAbs < q → sz (S q)^3 ≤ 8*(8*C+1)*(q:ℤ)^4) := by
    dsimp only [S]
    rw [dif_pos p]
    exact Classical.choose_spec (h.lifts q p)
  refine ⟨S,⟨?_,fun q p => (f q p).2.1⟩,8*(8*C+1),C.natAbs,
    fun q b => (f q (by omega)).2.2 b⟩
  intro q r qp rp d i
  have e : red q (S r) = red q (S q) := by
    rw [←red_down d, (f r rp).1, h.reduce q r qp d rp, (f q qp).1]
  exact Int.dvd_iff_emod_eq_zero.mpr
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (congrFun e i))

theorem search_iff : Search n ↔ Critical n := by
  refine ⟨fun h => ?_,search_of_critical⟩
  obtain ⟨c,U,k⟩ := h.profile
  exact k.critical

theorem criterion (d : ∀ n : ℤ, DensityClaim n) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → Search n := by
  refine ⟨fun h n e => search_of_critical (critical_of_rep ((h n).mpr e)),fun h n => ?_⟩
  exact ⟨mod_9_of_isSumOfThreeCubes n,fun e => (critical_iff (d n)).mp (search_iff.mp (h n e))⟩

#print axioms Profile.lifts
#print axioms Profile.critical
#print axioms search_iff
#print axioms criterion

end
end ThreeCubesResearch.LF
