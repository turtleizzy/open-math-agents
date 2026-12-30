import Dec29FXTiersPartition

/-! One step of the recursive moment bound, with the probabilistic
independence of the children expressed by the singleton condition. -/
namespace ThreeCubesResearch.FX.Tiers

open Finset

variable {α Ω : Type*} [Fintype α] [DecidableEq α] {k : ℕ}

theorem product_power (f : Fin (2*k) → ℝ) (hk : 0 < k) :
    ∏ i, f i ≤ ∑ i, (f i)^(2*k) := by
  have hn : (univ : Finset (Fin (2*k))).Nonempty :=
    ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image univ (fun i => |f i|) hn
  have hev : Even (2*k) := Nat.even_mul.mpr (Or.inl even_two)
  calc
    _ ≤ |∏ i, f i| := le_abs_self _
    _ = ∏ i, |f i| := by rw [abs_prod]
    _ ≤ ∏ _i : Fin (2*k), |f j| := prod_le_prod (fun _ _ => abs_nonneg _) hmax
    _ = (f j)^(2*k) := by rw [prod_const,card_univ,Fintype.card_fin,hev.pow_abs]
    _ ≤ _ := single_le_sum (fun i _ => hev.pow_nonneg (f i)) hj

theorem parent_bound (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (f : α → Ω → ℝ)
    (hk : 0 < k) (hL : Monotone L) (h1 : L (fun _ => 1) = 1)
    (hpos : ∀ i x, 0 ≤ f i x)
    (hs : ∀ w : Fin (2*k) → α, (∃ a, (univ.filter fun i => w i = a).card = 1) →
       L (fun x => ∏ i, (f (w i) x - L (f (w i)))) = 0)
    {C A B : ℝ} (hC : 0 < C) (hA : 0 < A) (hB : 0 < B)
    (hm : ∀ i, L (f i) ≤ A*C)
    (hf : ∀ i, L (fun x => f i x ^ (2*k)) ≤ B * C ^ (2*k)) :
    L (fun x => ((∑ i, (f i x - L (f i)))^2)^k) ≤
      ((2*k:ℕ):ℝ) * (B + A ^ (2*k)) * (k:ℝ)^(2*k) *
        ((Fintype.card α:ℝ) * C^2)^k := by
  let g : α → Ω → ℝ := fun i x => f i x - L (f i)
  have hev : Even (2*k) := Nat.even_mul.mpr (Or.inl even_two)
  have hg (i : α) : L (fun x => g i x ^ (2*k)) ≤ (B + A^(2*k))*C^(2*k) := by
    let c := (A*C)^(2*k)
    have hc : L (fun _ => c) = c := by
      have h : (fun _ : Ω => c) = c • (fun _ => (1:ℝ)) := by
        funext
        simp
      rw [h,map_smul,h1,smul_eq_mul,mul_one]
    have hp : 0 ≤ L (f i) := (map_zero L).ge.trans (hL (hpos i))
    have hpt : (fun x => g i x ^ (2*k)) ≤ (fun x => f i x ^ (2*k)) + (fun _ => c) := by
      intro x
      change g i x ^ (2*k) ≤ f i x ^ (2*k) + c
      rw [←hev.pow_abs (g i x)]
      rcases le_total (L (f i)) (f i x) with h|h
      · rw [abs_of_nonneg (show 0 ≤ g i x from sub_nonneg.mpr h)]
        exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self _ hp) _).trans
          (le_add_of_nonneg_right (hev.pow_nonneg _))
      · rw [abs_of_nonpos (show g i x ≤ 0 from sub_nonpos.mpr h)]
        unfold g
        rw [neg_sub]
        exact (pow_le_pow_left₀ (sub_nonneg.mpr h)
          ((sub_le_self _ (hpos i x)).trans (hm i)) _).trans
            (le_add_of_nonneg_left (hev.pow_nonneg _))
    have h := hL hpt
    rw [map_add,hc] at h
    unfold c at h
    rw [mul_pow] at h
    rw [add_mul]
    exact h.trans (add_le_add_left (hf i) _)
  let M := ((2*k:ℕ):ℝ) * ((B + A^(2*k))*C^(2*k))
  have hM : 0 < M := by unfold M; positivity
  have hprod (w : Fin (2*k) → α) : L (fun x => ∏ i, g (w i) x) ≤ M := by
    have hp : (fun x => ∏ i, g (w i) x) ≤
        ∑ i, fun x => g (w i) x ^ (2*k) := by
      intro x
      rw [Finset.sum_apply]
      exact product_power (fun i => g (w i) x) hk
    refine (hL hp).trans ?_
    rw [map_sum]
    apply le_trans (sum_le_sum (fun i _ => hg (w i)))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have p1 (w : Fin (2*k) → α) :
      (M⁻¹ • L) (fun x => ∏ i, g (w i) x) ≤ 1 := by
    rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_le_iff₀ hM,mul_one]
    exact hprod w
  have p0 (w : Fin (2*k) → α) (ha : ∃ a, (univ.filter fun i => w i = a).card = 1) :
      (M⁻¹ • L) (fun x => ∏ i, g (w i) x) ≤ 0 := by
    unfold g
    rw [LinearMap.smul_apply,smul_eq_mul,hs w ha,mul_zero]
  have h := Horocycle.even_moment (M⁻¹ • L) g hk le_rfl p1 p0
  rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_le_iff₀ hM,mul_zero,add_zero] at h
  simp_rw [←pow_mul]
  refine h.trans ?_
  unfold M
  rw [mul_pow (Fintype.card α:ℝ),←pow_mul]
  exact le_of_eq (by ring)

#print axioms product_power
#print axioms parent_bound

end ThreeCubesResearch.FX.Tiers
