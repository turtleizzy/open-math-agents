import HBMTranslatedPrimitive

/-! The elementary harmonic bound for the divisor-weighted square-reciprocal
tail which occurs when completing the primitive density. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedDivisorTail
open scoped Classical
open Finset HBMTranslatedPrimitive

theorem tail {D : ℕ} (dp : 0<D) (B : ℕ) :
    ∑ h ∈ Ioc D B,1/(h:ℝ)^2≤1/(D:ℝ) := by
  have eq := Finset.sum_Ico_add' (fun h : ℕ => (1:ℝ)/(h:ℝ)^2) D B 1
  rw [Finset.Ico_add_one_right_eq_Icc,show Icc (D+1) B=Ioc D B by ext n;simp] at eq
  rw [←eq]
  simpa only [Nat.cast_add,Nat.cast_one] using inverse_square_tail (B:=B) dp

theorem all (B : ℕ) : ∑ h ∈ Icc 1 B,1/(h:ℝ)^2≤2 := by
  by_cases p : 1≤B
  · have split : Icc 1 B=insert 1 (Ioc 1 B) := by ext n;simp;omega
    rw [split,sum_insert (by simp)]
    have bound := tail (D:=1) (by decide) B
    norm_num at bound ⊢
    linarith
  · simp [show B=0 by omega]

private theorem slice {d : ℕ} (dp : 0<d) (D B : ℕ) :
    ∑ m ∈ (Ioc D B).filter (fun m => d∣m),1/(m:ℝ)^2 ≤
      (1/(d:ℝ)^2)*∑ h ∈ Ioc (D/d) (B/d),1/(h:ℝ)^2 := by
  let sub := (Ioc D B).filter (fun m => d∣m)
  let red (m : ℕ) := m/d
  have eq {m : ℕ} (hm : m∈sub) : d*red m=m := Nat.mul_div_cancel' (mem_filter.1 hm).2
  have into {m : ℕ} (hm : m∈sub) : red m∈Ioc (D/d) (B/d) := by
    obtain ⟨lo,hi⟩ := mem_Ioc.1 (mem_filter.1 hm).1
    apply mem_Ioc.2
    refine ⟨(Nat.div_lt_iff_lt_mul dp).2 ?_,(Nat.le_div_iff_mul_le dp).2 ?_⟩ <;> rwa [Nat.mul_comm,eq hm]
  have inj : Set.InjOn red (sub:Set ℕ) := fun _ hx _ hy h => (eq hx).symm.trans
    ((congrArg (fun z => d*z) h).trans (eq hy))
  calc
    _ = (1/(d:ℝ)^2)*(∑ m ∈ sub,1/(red m:ℝ)^2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m hm
      have e : (d:ℝ)*(red m:ℝ)=m := by exact_mod_cast eq hm
      rw [←e,mul_pow]
      ring
    _ = (1/(d:ℝ)^2)*(∑ h ∈ sub.image red,1/(h:ℝ)^2) := by rw [sum_image inj]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg
      · intro h hh
        obtain ⟨m,hm,rfl⟩ := mem_image.1 hh
        exact into hm
      · intros;positivity

private theorem slice_bound {d D : ℕ} (dp : 0<d) (Dp : 0<D) (B : ℕ) :
    ∑ m ∈ (Ioc D B).filter (fun m => d∣m),1/(m:ℝ)^2 ≤
      if d≤D then 2/(D:ℝ)*(1/(d:ℝ)) else 2/(d:ℝ)^2 := by
  apply (slice dp D B).trans
  have dr : (0:ℝ)<d := by exact_mod_cast dp
  have Dr : (0:ℝ)<D := by exact_mod_cast Dp
  by_cases ed : d≤D
  · rw [if_pos ed]
    let h := D/d
    have hp : 0<h := Nat.div_pos ed dp
    have hr : (0:ℝ)<h := by exact_mod_cast hp
    apply (mul_le_mul_of_nonneg_left (tail hp (B/d)) (by positivity : 0≤1/(d:ℝ)^2)).trans
    have next := (Nat.div_lt_iff_lt_mul dp).1 (Nat.lt_succ_self (D/d))
    have hb := Nat.mul_le_mul_right d (show h+1≤2*h by omega)
    have maxD : (D:ℝ)≤2*h*d := by exact_mod_cast (le_trans next.le hb)
    field_simp
    nlinarith
  · rw [if_neg ed,Nat.div_eq_of_lt (Nat.lt_of_not_ge ed),←Finset.Icc_succ_left_eq_Ioc]
    apply (mul_le_mul_of_nonneg_left (all (B/d)) (by positivity : 0≤1/(d:ℝ)^2)).trans_eq
    ring

/-- Uniform bound valid for every finite endpoint B, or in the limit B→∞. -/
theorem divisor_tail {D : ℕ} (Dp : 0<D) (B : ℕ) :
    ∑ m ∈ Ioc D B,(m.divisors.card:ℝ)/(m:ℝ)^2 ≤
      (2/(D:ℝ))*((∑ n ∈ Icc 1 D,1/(n:ℝ))+1) := by
  by_cases db : D≤B
  case neg =>
    rw [Ioc_eq_empty (by omega),sum_empty]
    positivity
  have exchange (m : ℕ) (hm : m∈Ioc D B) :
      (m.divisors.card:ℝ)/(m:ℝ)^2=∑ d ∈ Icc 1 B,(if d∣m then 1/(m:ℝ)^2 else 0) := by
    have mp : 0 < m := lt_trans Dp (mem_Ioc.1 hm).1
    have set : (Icc 1 B).filter (fun d => d∣m)=m.divisors := by
      ext d
      simp only [mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,mp.ne'⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 mp,(Nat.le_of_dvd mp h.1).trans (mem_Ioc.1 hm).2⟩,h.1⟩⟩
    rw [←sum_filter,set]
    simp [div_eq_mul_inv]
  rw [sum_congr rfl exchange,sum_comm]
  simp_rw [←sum_filter]
  apply (sum_le_sum (fun d (hd : d∈Icc 1 B) => slice_bound (mem_Icc.1 hd).1 Dp B)).trans
  have split : Icc 1 B=Icc 1 D ∪ Ioc D B := by ext n;simp;omega
  have dis : Disjoint (Icc 1 D) (Ioc D B) := disjoint_left.2 (fun n a b => (Nat.not_lt_of_ge (mem_Icc.1 a).2) (mem_Ioc.1 b).1)
  rw [split,sum_union dis]
  have left : ∑ d ∈ Icc 1 D,(if d≤D then 2/(D:ℝ)*(1/(d:ℝ)) else 2/(d:ℝ)^2)=
      2/(D:ℝ)*(∑ n ∈ Icc 1 D,1/(n:ℝ)) := by
    rw [mul_sum]
    exact sum_congr rfl (fun d hd => if_pos (mem_Icc.1 hd).2)
  have right : ∑ d ∈ Ioc D B,(if d≤D then 2/(D:ℝ)*(1/(d:ℝ)) else 2/(d:ℝ)^2)=
      2*(∑ n ∈ Ioc D B,1/(n:ℝ)^2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro d hd
    rw [if_neg (Nat.not_le_of_gt (mem_Ioc.1 hd).1)]
    ring
  rw [left,right,mul_add,mul_one]
  apply add_le_add (le_refl _)
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (tail Dp B) (by norm_num : (0:ℝ)≤2)

#print axioms divisor_tail
end ThreeCubesResearch.HBMTranslatedDivisorTail
