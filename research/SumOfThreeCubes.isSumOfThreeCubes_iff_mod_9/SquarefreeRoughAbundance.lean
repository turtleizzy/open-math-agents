import SquarefreeSieveTowerBound

/-! The genuine Y-rough census exceeds any fixed multiple of Z^195 for arbitrarily
large Z, with Y=Z^7 and box side X=Z^98. -/
namespace ThreeCubesResearch.SquarefreeBonferroni
open Finset Real SquarefreeMertensBlocks SquarefreeCubicDensities

private theorem logs_small (A κ : ℝ) (ha : 0≤A) (hk : 0<κ) :
    ∃T:ℕ,2≤T ∧ ∀z:ℝ,(T:ℝ)≤z → A*(log (z^7))^3<κ*z := by
  obtain ⟨t,ht⟩ := exists_nat_gt (720*(343*A)^2/κ^2)
  refine ⟨max 2 t,le_max_left _ _,?_⟩;intro z hz
  have z2 : (2:ℝ)≤z := (by exact_mod_cast le_max_left 2 t : (2:ℝ)≤(max 2 t:ℕ)).trans hz
  have zz : 0<z := by linarith
  have hlog := log_nonneg (by linarith : 1≤z)
  have threshold := (div_lt_iff₀ (by positivity : (0:ℝ)<κ^2)).mp (lt_of_lt_of_le ht (le_trans (by exact_mod_cast le_max_right 2 t) hz))
  have hp := pow_div_factorial_le_exp (log z) hlog 6
  rw [exp_log zz] at hp
  norm_num at hp
  have s : (A*(log (z^7))^3)^2 < (κ*z)^2 := by
    rw [log_pow];push_cast
    calc _ = (343*A)^2*(log z)^6 := by ring
         _ ≤ (343*A)^2*(720*z) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
         _ < _ := by linarith only [mul_lt_mul_of_pos_right threshold zz]
  exact (sq_lt_sq₀ (by rw [log_pow];positivity) (by positivity)).mp s

private theorem tower_large {B : ℕ} (hb:2≤B) (N : ℕ) : N≤tower B (3*N) := by
  have m : N≤2^(3*N) := (show N<2^N from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact (show N<2^N from Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left hb N).trans (Nat.pow_le_pow_right (by omega) m))

theorem grid_abundance_at (mertens : MertensInput) (a b c d : ℤ) (cop : IsCoprime a d) (model : RoughGrid a b c d) (H L e : ℕ) (he:96≤e) :
    ∃Z:ℕ,L≤Z ∧ 2≤Z ∧ H*Z^195<(gridSurvivors model.hit (Z^98) (pool (Z^7))).card := by
  obtain ⟨B,b2,κ,hk,tb⟩ := grid_tower_bound mertens a b c d cop model e he
  let C : ℕ := 3^(3^e)
  obtain ⟨T,ht,logs⟩ := logs_small ((H:ℝ)+3*C) κ (by positivity) hk
  let M := max (max L T) (∏p∈pool (B^7),p)
  let Z := tower B (3*M)
  have lm : L≤M := (le_max_left _ _).trans (le_max_left _ _)
  have tm : T≤M := (le_max_right _ _).trans (le_max_left _ _)
  have mz : M≤Z := tower_large b2 M
  have z2 := ht.trans (tm.trans mz)
  have zreal : (1:ℝ)≤Z := by exact_mod_cast (show 1≤Z by omega)
  have zpos : 0<(Z:ℝ) := by linarith
  have ε := logs (Z:ℝ) (by exact_mod_cast tm.trans mz)
  have base := tb M ((le_max_right _ _).trans mz)
  change κ*(Z:ℝ)^196/(log ((Z:ℝ)^7))^3≤((gridSurvivors model.hit (Z^98) (pool (Z^7))).card:ℝ) + (Z:ℝ)^96*((C*Z:ℕ):ℝ)*(2*(Z:ℝ)^98+(Z:ℝ)^96) at base
  have logpos : 0<log ((Z:ℝ)^7) := by
    have lz : 1<(Z:ℝ) := by exact_mod_cast (show 1<Z by omega)
    rw [log_pow];exact mul_pos (by norm_num) (log_pos lz)
  have LHS : ((H:ℝ)+3*C)*(Z:ℝ)^195 < κ*(Z:ℝ)^196/(log ((Z:ℝ)^7))^3 := by
    apply (lt_div_iff₀ (pow_pos logpos _)).mpr
    calc _ = (((H:ℝ)+3*C)*(log ((Z:ℝ)^7))^3)*(Z:ℝ)^195 := by ring
         _ < (κ*(Z:ℝ))*(Z:ℝ)^195 := mul_lt_mul_of_pos_right ε (pow_pos zpos _)
         _ = _ := by ring
  have error : (Z:ℝ)^96*((C*Z:ℕ):ℝ)*(2*(Z:ℝ)^98+(Z:ℝ)^96)≤3*(C:ℝ)*(Z:ℝ)^195 := by
    push_cast
    have sm : (Z:ℝ)^96≤(Z:ℝ)^98 := pow_le_pow_right₀ zreal (by decide)
    calc _ ≤ (Z:ℝ)^96*(C*Z)*(2*(Z:ℝ)^98+(Z:ℝ)^98) := by gcongr
         _ = _ := by ring
  refine ⟨Z,lm.trans mz,z2,?_⟩
  have goal : (H:ℝ)*(Z:ℝ)^195<((gridSurvivors model.hit (Z^98) (pool (Z^7))).card:ℝ) := by
    linarith only [LHS.trans_le base,error]
  exact_mod_cast goal

theorem rough_abundance (mertens : MertensInput) (a b c d : ℤ) (cop : IsCoprime a d) (H L : ℕ) :
    ∃Z:ℕ,L≤Z ∧ 2≤Z ∧ H*Z^195<(survivors a b c d (Z^98) (pool (Z^7))).card :=
  grid_abundance_at mertens a b c d cop (homogeneousGrid a b c d cop) H L 96 (by decide)

#print axioms rough_abundance
end ThreeCubesResearch.SquarefreeBonferroni
