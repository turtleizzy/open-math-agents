import AbelWindow

open Filter Topology

namespace A399669

/-- A beta weight positive only when the prime lies between `D^k` and `(2*D)^k`. -/
noncomputable def scaledWindow (D : ℕ) (y : ℝ) :=
  y^11*(1-y)^(16*D-13)*(2*(D:ℝ)*y-1)*(1-D*y)

noncomputable def scaledMass (D : ℕ) :=
  -betaMoment 11 (16*D-13) + (3*(D:ℝ))*betaMoment 12 (16*D-13)
    - (2*(D:ℝ)^2)*betaMoment 13 (16*D-13)

private theorem beta_ratio (j b : ℕ) :
    betaMoment (j+1) b = ((j+1:ℕ):ℝ)/((j+b+2:ℕ):ℝ)*betaMoment j b := by
  unfold betaMoment
  rw [show j+1+b+1=(j+b+1)+1 by omega, Nat.factorial_succ (j+b+1), Nat.factorial_succ j]
  push_cast
  have h0 : 0 < ((j+b+1).factorial:ℝ) := by positivity
  field_simp
  ring

theorem scaledMass_pos (D : ℕ) (hD : 1 ≤ D) : 0 < scaledMass D := by
  let b := 16*D-13
  have h1 : 11+b+2=16*D := by dsimp [b]; omega
  have h2 : 12+b+2=16*D+1 := by dsimp [b]; omega
  have hD' : 0<(D:ℝ) := by exact_mod_cast hD
  have hm : scaledMass D = betaMoment 11 b * (2*(D:ℝ)+5) / (4*(16*D+1)) := by
    change -betaMoment 11 b + _ * betaMoment 12 b - _ * betaMoment 13 b = _
    rw [beta_ratio 12 b, beta_ratio 11 b, h1, h2]
    push_cast
    field_simp
    ring
  rw [hm]
  have hB : 0 < betaMoment 11 b := by unfold betaMoment; positivity
  positivity

private theorem scaled_window_term (w : ℕ → ℝ) (D : ℕ) (u : ℝ) (n : ℕ) :
    let b := 16*D-13
    w n/(n:ℝ)^(1+u)*scaledWindow D ((n:ℝ)^(-u)) =
      -betaTerm w u 11 b n+(3*(D:ℝ))*betaTerm w u 12 b n-(2*(D:ℝ)^2)*betaTerm w u 13 b n := by
  unfold betaTerm scaledWindow
  ring

theorem scaled_window_summable (w : ℕ → ℝ) (hw : w 0=0)
    (hs : ∀ u : ℝ, 0<u → Summable (fun n => w n/(n:ℝ)^(1+u))) {u : ℝ} (hu : 0<u) (D : ℕ) :
    Summable fun n : ℕ => u*(w n/(n:ℝ)^(1+u))*scaledWindow D ((n:ℝ)^(-u)) := by
  let b := 16*D-13
  have s (j : ℕ) := moment_summable w hw hs hu j b
  exact ((((s 11).neg.add ((s 12).mul_left (3*(D:ℝ)))).sub ((s 13).mul_left (2*(D:ℝ)^2))).mul_left u).congr
    (fun n => by simp only [b,mul_assoc,scaled_window_term])

theorem scaled_window_limit (w : ℕ → ℝ) (hw : w 0=0)
    (hs : ∀ u : ℝ, 0<u → Summable (fun n => w n/(n:ℝ)^(1+u))) {c : ℝ}
    (hlim : Tendsto (fun u : ℝ => u* ∑' n : ℕ, w n/(n:ℝ)^(1+u)) (𝓝[>] 0) (𝓝 c)) (D : ℕ) :
    Tendsto (fun u : ℝ => ∑' n : ℕ, u*(w n/(n:ℝ)^(1+u))*scaledWindow D ((n:ℝ)^(-u)))
      (𝓝[>] 0) (𝓝 (c*scaledMass D)) := by
  let b := 16*D-13
  let A := 3*(D:ℝ)
  let B := 2*(D:ℝ)^2
  have hm (j : ℕ) := moment_limit w hw hs hlim j b
  have h := ((hm 11).neg.add ((hm 12).const_mul A)).sub ((hm 13).const_mul B)
  convert h.congr' ?_ using 1
  · dsimp [A,B,scaledMass,b];ring
  filter_upwards [show ∀ᶠ u : ℝ in 𝓝[>] 0,0<u from self_mem_nhdsWithin] with u hu
  have hL (j : ℕ) := moment_summable w hw hs hu j b
  change -(u*∑' n, betaTerm w u 11 b n)+A*(u*∑' n, betaTerm w u 12 b n)-B*(u*∑' n, betaTerm w u 13 b n) = _
  rw [show -(u*∑' n, betaTerm w u 11 b n)+A*(u*∑' n, betaTerm w u 12 b n)-B*(u*∑' n, betaTerm w u 13 b n)=
      u*((-(∑' n,betaTerm w u 11 b n)+A*∑' n,betaTerm w u 12 b n)-B*∑' n,betaTerm w u 13 b n) by ring]
  rw [←tsum_neg,←(hL 12).tsum_mul_left A,←(hL 13).tsum_mul_left B,
    ←(hL 11).neg.tsum_add ((hL 12).mul_left A),←((hL 11).neg.add ((hL 12).mul_left A)).tsum_sub ((hL 13).mul_left B),←tsum_mul_left]
  exact tsum_congr (fun n => by simp only [A,B,b,mul_assoc,scaled_window_term])

theorem scaled_window_nonpos (D : ℕ) (hD : 0 < D) (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hout : y ∉ Set.Ioo (1/(2*(D:ℝ))) (1/(D:ℝ))) : scaledWindow D y ≤ 0 := by
  have h : 0 < (D:ℝ) := by exact_mod_cast hD
  have h' : 0 < 2*(D:ℝ) := by positivity
  have hn : 0 ≤ y^11*(1-y)^(16*D-13) := mul_nonneg (pow_nonneg hy.1 _) (pow_nonneg (by linarith [hy.2]) _)
  unfold scaledWindow
  rcases not_and_or.mp hout with hlow | hhigh
  · have H := (le_div_iff₀ h').mp (le_of_not_gt hlow)
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hn (by nlinarith))
      (by nlinarith [mul_nonneg h.le hy.1])
  · have H := (div_le_iff₀ h).mp (le_of_not_gt hhigh)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hn (by nlinarith)) (by nlinarith)

theorem scaled_window_le_one (D : ℕ) (hD : 0 < D) (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    scaledWindow D y ≤ 1 := by
  by_cases inside : y ∈ Set.Ioo (1/(2*(D:ℝ))) (1/(D:ℝ))
  · have h : 0<(D:ℝ) := by exact_mod_cast hD
    have hl := (div_lt_iff₀ (show 0<2*(D:ℝ) by positivity)).mp inside.1
    have hr := (lt_div_iff₀ h).mp inside.2
    have h1 : y^11 ≤ 1 := pow_le_one₀ hy.1 hy.2
    have h2 : (1-y)^(16*D-13) ≤ 1 := pow_le_one₀ (by linarith [hy.2]) (by linarith [hy.1])
    have hpow : 0 ≤ (1-y)^(16*D-13) := pow_nonneg (by linarith [hy.2]) _
    have hypos : 0 ≤ y^11 := pow_nonneg hy.1 _
    have fpos : 0 ≤ 2*(D:ℝ)*y-1 := by nlinarith only [hl]
    have fbound : 2*(D:ℝ)*y-1 ≤ 1 := by nlinarith only [hr]
    have gpos : 0 ≤ 1-(D:ℝ)*y := by nlinarith only [hr]
    have gbound : 1-(D:ℝ)*y ≤ 1 := by nlinarith only [mul_nonneg h.le hy.1]
    unfold scaledWindow
    calc
      y^11*(1-y)^(16*D-13)*(2*(D:ℝ)*y-1)*(1-D*y) ≤ 1*1*1*1 := by gcongr
      _ = 1 := by norm_num
  · exact (scaled_window_nonpos D hD y hy inside).trans zero_le_one

end A399669
