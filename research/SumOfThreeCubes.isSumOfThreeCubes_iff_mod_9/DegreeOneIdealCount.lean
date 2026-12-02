import DegreeOnePrimeEuler

/-! The ideal-counting asymptotic gives logarithmic growth of partial sums of reciprocal norms. -/
noncomputable section
namespace ThreeCubesResearch.DegreeOnePrimeEuler
open NumberField Filter Finset
open scoped nonZeroDivisors Topology

variable (K : Type*) [Field K] [NumberField K]

theorem card_ideals (Y : ℕ) :
    (ideals K Y).card = Nat.card {I : (Id K)⁰ // Ideal.absNorm (I:Id K) ≤ Y} := by
  classical
  let E : ↥(ideals K Y) ≃ {I : (Id K)⁰ // Ideal.absNorm (I:Id K) ≤ Y} :=
    { toFun := fun I => ⟨⟨I.1,mem_nonZeroDivisors_iff_ne_zero.mpr ((mem_ideals ..).mp I.2).1⟩,
                          ((mem_ideals ..).mp I.2).2⟩
      invFun := fun I => ⟨I.1.1,(mem_ideals ..).mpr ⟨mem_nonZeroDivisors_iff_ne_zero.mp I.1.2,I.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr E

theorem ideal_count_limit :
    Tendsto (fun Y : ℕ => ((ideals K Y).card : ℝ)/Y)
      atTop (𝓝 (dedekindZeta_residue K)) := by
  have lim := (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, Nat.cast_le, ←card_ideals, dedekindZeta_residue_def] using lim

theorem harmonic_growth :
    ∃ C : ℝ, 0<C ∧ ∃ b : ℕ, ∀ j : ℕ,
      C*j ≤ ∑ I ∈ ideals K (8^(j+b)), normInv K I := by
  classical
  let R := dedekindZeta_residue K
  have pos := dedekindZeta_residue_pos K
  have pos' : 0<R := pos
  have lim := ideal_count_limit K
  have lo : ∀ᶠ y:ℕ in atTop, R/2 < ((ideals K y).card:ℝ)/y :=
    lim.eventually_const_lt (by dsimp [R]; linarith)
  have hi : ∀ᶠ y:ℕ in atTop, ((ideals K y).card:ℝ)/y < 2*R :=
    lim.eventually_lt_const (by dsimp [R]; linarith)
  obtain ⟨b,hb⟩ := eventually_atTop.mp (lo.and hi)
  refine ⟨R/4,by linarith,b,?_⟩
  intro j
  induction j with
  | zero =>
    simp only [Nat.cast_zero,mul_zero]
    apply sum_nonneg
    intro i _
    unfold normInv
    positivity
  | succ j ih =>
    let y : ℕ := 8^(j+b)
    have yp : 0<y := by dsimp [y]; positivity
    have yb : b≤y := by
      have h := Nat.lt_pow_self (by decide : 1<8) (n:=j+b)
      omega
    have high := (hb (8*y) (by omega)).1
    have low := (hb y yb).2
    have yR : (0:ℝ)<y := by exact_mod_cast yp
    rw [lt_div_iff₀ (by positivity)] at high
    rw [div_lt_iff₀ yR] at low
    let S := ideals K y
    let T := ideals K (8*y)
    have sub : S⊆T := fun I hi => (mem_ideals ..).mpr
      ⟨((mem_ideals ..).mp hi).1,((mem_ideals ..).mp hi).2.trans (by omega)⟩
    have wt : (R/4)*(8*y) ≤ ((T\S).card:ℝ) := by
      have le := card_le_card sub
      rw [card_sdiff_of_subset sub,Nat.cast_sub le]
      change R / 4 * (8 * (y:ℝ)) ≤ ((ideals K (8*y)).card:ℝ)-((ideals K y).card:ℝ)
      push_cast at high
      linarith
    have inc : R/4≤∑ I ∈ T\S, normInv K I := by
      calc
        R/4 ≤ ((T\S).card:ℝ) * (8*(y:ℝ))⁻¹ := by
          rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
          exact wt
        _ = ∑ _I ∈ T\S, (8*(y:ℝ))⁻¹ := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro I hi
          obtain ⟨h0,hN⟩ := (mem_ideals ..).mp (mem_sdiff.mp hi).1
          have h : (0:ℝ)<Ideal.absNorm I := by
            exact_mod_cast Nat.pos_of_ne_zero (fun e => h0 (Ideal.absNorm_eq_zero_iff.mp e))
          unfold normInv
          exact inv_anti₀ h (by exact_mod_cast hN)
    have totals := sum_sdiff sub (f:=normInv K)
    have changePow : 8^(j+1+b)=8*y := by dsimp [y]; rw [show j+1+b=j+b+1 by omega,pow_succ,mul_comm]
    rw [changePow,Nat.cast_succ]
    change R/4*((j:ℝ)+1) ≤ ∑ I ∈ T, normInv K I
    change R/4*(j:ℝ) ≤ ∑ I ∈ S, normInv K I at ih
    linarith
#print axioms harmonic_growth
end ThreeCubesResearch.DegreeOnePrimeEuler
