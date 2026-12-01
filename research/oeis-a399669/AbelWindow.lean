import Mathlib

open Filter Topology

namespace A399669

/-- Beta integral for the polynomial `y^j (1-y)^b`, computed by its recursion. -/
noncomputable def betaMoment (j b : ℕ) : ℝ := (j.factorial:ℝ)*b.factorial/(j+b+1).factorial

private theorem beta_step (j b : ℕ) : betaMoment j (b+1) = betaMoment j b-betaMoment (j+1) b := by
  unfold betaMoment
  have hj : 0 < ((j+b+1).factorial:ℝ) := by positivity
  rw [show j+(b+1)+1=(j+b+1)+1 by omega,show j+1+b+1=(j+b+1)+1 by omega]
  simp only [Nat.factorial_succ b,Nat.factorial_succ j,Nat.factorial_succ (j+b+1),Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

noncomputable def betaTerm (w : ℕ → ℝ) (u : ℝ) (j b n : ℕ) : ℝ :=
  w n / (n:ℝ)^(1+u) * ((n:ℝ)^(-u))^j * (1-(n:ℝ)^(-u))^b

private theorem term_zero (w : ℕ → ℝ) (hw : w 0=0) (u : ℝ) (j n : ℕ) :
    betaTerm w u j 0 n=w n/(n:ℝ)^(1+((j:ℝ)+1)*u) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [betaTerm,hw]
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold betaTerm
  rw [pow_zero,mul_one, ←Real.rpow_natCast ((n:ℝ)^(-u)) j,←Real.rpow_mul hpos.le,
    show -u*(j:ℝ) = -((j:ℝ)*u) by ring,Real.rpow_neg hpos.le,
    show 1+((j:ℝ)+1)*u=1+u+(j:ℝ)*u by ring,Real.rpow_add hpos (1+u) ((j:ℝ)*u)]
  ring

private theorem term_step (w : ℕ → ℝ) (u : ℝ) (j b n : ℕ) :
    betaTerm w u j (b+1) n=betaTerm w u j b n-betaTerm w u (j+1) b n := by
  unfold betaTerm; rw [pow_succ (1-_) b,pow_succ _ j];ring

theorem moment_summable (w : ℕ → ℝ) (hw : w 0=0)
    (hs : ∀ u : ℝ, 0<u → Summable (fun n => w n/(n:ℝ)^(1+u)))
    {u : ℝ} (hu : 0<u) (j b : ℕ) : Summable (betaTerm w u j b) := by
  induction b generalizing j with
  | zero => simpa only [funext (term_zero w hw u j)] using hs (((j:ℝ)+1)*u) (by positivity)
  | succ b ih => exact ((ih j).sub (ih (j+1))).congr (fun n => (term_step ..).symm)

theorem moment_limit (w : ℕ → ℝ) (hw : w 0=0)
    (hs : ∀ u : ℝ, 0<u → Summable (fun n => w n/(n:ℝ)^(1+u))) {c : ℝ}
    (hlim : Tendsto (fun u : ℝ => u * ∑' n : ℕ, w n/(n:ℝ)^(1+u)) (𝓝[>] 0) (𝓝 c))
    (j b : ℕ) : Tendsto (fun u : ℝ => u * ∑' n, betaTerm w u j b n) (𝓝[>] 0) (𝓝 (c*betaMoment j b)) := by
  induction b generalizing j with
  | zero =>
    let d := (j:ℝ)+1
    have hd : 0<d := by dsimp [d]; positivity
    have hz : Tendsto (fun u : ℝ => d*u) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · have hi : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using hi.const_mul d
      · filter_upwards [show ∀ᶠ u : ℝ in 𝓝[>] 0,0<u from self_mem_nhdsWithin] with u hu using mul_pos hd hu
    have hbeta : betaMoment j 0=1/d := by
      simp [betaMoment,d,Nat.factorial_succ];field_simp
    rw [hbeta,mul_one_div]
    apply ((hlim.comp hz).div_const d).congr
    intro u
    simp only [Function.comp_apply,funext (term_zero w hw u j)]
    dsimp [d]
    field_simp
  | succ b ih =>
    rw [beta_step,mul_sub]
    apply ((ih j).sub (ih (j+1))).congr'
    filter_upwards [show ∀ᶠ u : ℝ in 𝓝[>] 0,0<u from self_mem_nhdsWithin] with u hu
    rw [←mul_sub,←(moment_summable w hw hs hu j b).tsum_sub (moment_summable w hw hs hu (j+1) b)]
    congr 1
    exact tsum_congr (fun n => (term_step ..).symm)

/-- A polynomial minorant supported from above on the scale `2^k < p < 3^k`. -/
def window (y : ℝ) := y^14*(1-y)^20*(3*y-1)*(1-2*y)

private lemma window_term (w : ℕ→ℝ) (u : ℝ) (n : ℕ) :
    w n / (n:ℝ)^(1+u) * window ((n:ℝ)^(-u)) =
    -betaTerm w u 14 20 n + 5*betaTerm w u 15 20 n-6*betaTerm w u 16 20 n := by
  unfold betaTerm window; ring

lemma window_summable (w : ℕ → ℝ) (hw : w 0=0)
    (hs : ∀ u : ℝ, 0<u → Summable (fun n => w n/(n:ℝ)^(1+u))) {u : ℝ} (hu : 0<u) :
    Summable fun n : ℕ => u * (w n/(n:ℝ)^(1+u)) * window ((n:ℝ)^(-u)) := by
  have h := (((moment_summable w hw hs hu 14 20).neg.add ((moment_summable w hw hs hu 15 20).mul_left 5)).sub
    ((moment_summable w hw hs hu 16 20).mul_left 6)).mul_left u
  exact h.congr (fun n => by simp only [mul_assoc,window_term])

/-- A positive part of the pole can be detected on a single exponential window. -/
theorem window_limit (w : ℕ → ℝ) (hw : w 0=0)
    (hs : ∀ u : ℝ, 0<u → Summable (fun n => w n/(n:ℝ)^(1+u))) {c : ℝ}
    (hlim : Tendsto (fun u : ℝ => u* ∑' n : ℕ, w n/(n:ℝ)^(1+u)) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun u : ℝ => ∑' n : ℕ, u*(w n/(n:ℝ)^(1+u))*window ((n:ℝ)^(-u))) (𝓝[>] 0)
      (𝓝 (c*(-betaMoment 14 20+5*betaMoment 15 20-6*betaMoment 16 20))) := by
  have hm := moment_limit w hw hs hlim
  have h := (((hm 14 20).neg).add ((hm 15 20).const_mul 5)).sub ((hm 16 20).const_mul 6)
  convert h.congr' ?_ using 1
  · ring_nf
  filter_upwards [show ∀ᶠ u : ℝ in 𝓝[>] 0,0<u from self_mem_nhdsWithin] with u hu
  have hL (j : ℕ) := moment_summable w hw hs hu j 20
  rw [show -(u * ∑' n, betaTerm w u 14 20 n)+5*(u*∑' n, betaTerm w u 15 20 n)-6*(u*∑' n, betaTerm w u 16 20 n)=
    u*((-(∑' n,betaTerm w u 14 20 n)+5*∑' n,betaTerm w u 15 20 n)-6*∑' n,betaTerm w u 16 20 n) by ring]
  rw [←tsum_neg,←(hL 15).tsum_mul_left 5,←(hL 16).tsum_mul_left 6,
    ←(hL 14).neg.tsum_add ((hL 15).mul_left 5),←((hL 14).neg.add ((hL 15).mul_left 5)).tsum_sub ((hL 16).mul_left 6),←tsum_mul_left]
  exact tsum_congr (fun n => by rw [mul_assoc,window_term])

lemma window_nonpos (x : ℝ) (_hx : x ∈ Set.Icc (0:ℝ) 1) (hout : x ∉ Set.Ioo (1/3:ℝ) (1/2)) : window x ≤ 0 := by
  have hf : 0 ≤ x^14*(1-x)^20 := by positivity
  unfold window
  rcases not_and_or.mp hout with h|h
  · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hf (by linarith [le_of_not_gt h])) (by linarith [le_of_not_gt h])
  · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hf (by linarith [le_of_not_gt h])) (by linarith [le_of_not_gt h])

lemma window_le_two (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : window x ≤ 2 := by
  by_cases ht : x ∈ Set.Ioo (1/3:ℝ) (1/2)
  · obtain ⟨hl,hu⟩ := ht
    obtain ⟨hx0,hx1⟩ := hx
    have h1 : x^14 ≤ 1 := pow_le_one₀ hx0 hx1
    have h2 : (1-x)^20 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    unfold window
    calc x^14*(1-x)^20*(3*x-1)*(1-2*x) ≤ 1*1*2*1 := by gcongr <;> linarith
         _ = 2 := by norm_num
  · linarith [window_nonpos x hx ht]

lemma window_integral_pos : 0 < -betaMoment 14 20+5*betaMoment 15 20-6*betaMoment 16 20 := by
  norm_num [betaMoment,Nat.factorial]

end A399669
