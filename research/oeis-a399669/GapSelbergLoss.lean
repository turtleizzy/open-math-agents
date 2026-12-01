import Mathlib

namespace A399669.GapSelberg
open Finset Real

/-- The dimension-two local loss at the prime divisors of an integer gap. -/
noncomputable def gapLoss (h : ℕ) : ℝ :=
  ∏ p∈h.primeFactors, (1+2/(p:ℝ))

theorem one_le_gapLoss (h : ℕ) : 1 ≤ gapLoss h :=
  one_le_prod fun p _ => le_add_of_nonneg_right (by positivity)

private lemma expanded_loss {j H : ℕ} (hj : j∈Ioc 0 H) :
    gapLoss j = ∑ s∈H.primesLE.powerset, if (∏p∈s,p) ∣ j then (∏p∈s,2/(p:ℝ)) else 0 := by
  obtain ⟨hj0,hjH⟩ := mem_Ioc.1 hj
  have he : H.primesLE.powerset.filter (fun s => (∏p∈s,p) ∣ j) = j.primeFactors.powerset := by
    ext s
    rw [mem_filter,mem_powerset,mem_powerset]
    constructor
    · intro ⟨hs,hd⟩ p hp
      exact Nat.mem_primeFactors.2 ⟨(Nat.mem_primesLE.1 (hs hp)).2,(dvd_prod_of_mem _ hp).trans hd,hj0.ne'⟩
    · intro hs
      refine ⟨fun p hp => Nat.mem_primesLE.2 ⟨(Nat.le_of_dvd hj0 (Nat.dvd_of_mem_primeFactors (hs hp))).trans hjH,
        Nat.prime_of_mem_primeFactors (hs hp)⟩,?_⟩
      exact (Finset.prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd j)
  rw [←sum_filter,he,←prod_one_add]
  rfl

/-- Expanding the local losses and counting multiples gives a bounded mean,
uniformly in the final integer cutoff H. -/
theorem average_gap_loss :
    ∃ C : ℝ, 0<C ∧ ∀ H : ℕ, (∑ j∈Ioc 0 H,gapLoss j) ≤ C*H := by
  let B := ∑' n : ℕ, ((n:ℝ)^2)⁻¹
  refine ⟨exp (2*B),exp_pos _,?_⟩
  intro H
  let P := H.primesLE
  let w (p:ℕ) : ℝ := 2/p
  have hf (s : Finset ℕ) (hs : s∈P.powerset) : 0 < ∏p∈s,p :=
    prod_pos fun p hp => (Nat.mem_primesLE.1 (mem_powerset.1 hs hp)).2.pos
  have hcount (s : Finset ℕ) :
      (∑ j∈Ioc 0 H, if (∏p∈s,p) ∣ j then (∏p∈s,w p) else 0) =
        ((H/(∏p∈s,p):ℕ):ℝ)*(∏p∈s,w p) := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
  have hterm (s : Finset ℕ) (hs : s∈P.powerset) :
      ((H/(∏p∈s,p):ℕ):ℝ)*(∏p∈s,w p) ≤ H*(∏p∈s,2/((p:ℝ)^2)) := by
    let d := ∏p∈s,p
    have hd0 : 0 < (d:ℝ) := by exact_mod_cast hf s hs
    have hfloor : ((H/d:ℕ):ℝ) ≤ H/(d:ℝ) := (le_div_iff₀ hd0).2 (by exact_mod_cast Nat.div_mul_le_self H d)
    have hw : 0 ≤ ∏p∈s,w p := prod_nonneg fun p _ => by dsimp [w];positivity
    apply (mul_le_mul_of_nonneg_right hfloor hw).trans_eq
    have hn : ∏p∈s,(2/((p:ℝ)^2)) = (∏p∈s,w p)/(d:ℝ) := by
      dsimp [d]
      rw [Nat.cast_prod,←Finset.prod_div_distrib]
      apply prod_congr rfl
      intro p hp
      dsimp [w]
      ring
    rw [hn]
    ring
  have heu : ∏p∈P,(1+2/((p:ℝ)^2)) ≤ exp (2*B) := by
    have hs : ∑p∈P,((p:ℝ)^2)⁻¹ ≤ B :=
      (Real.summable_nat_pow_inv.2 (by decide : 1<2)).sum_le_tsum _ (fun _ _ => by positivity)
    calc
      _ ≤ ∏p∈P,exp (2*((p:ℝ)^2)⁻¹) := prod_le_prod (fun p _ => by positivity) fun p _ => by
        rw [div_eq_mul_inv];linarith [Real.add_one_le_exp (2*((p:ℝ)^2)⁻¹)]
      _ = exp (2*∑p∈P,((p:ℝ)^2)⁻¹) := by rw [←Real.exp_sum,←mul_sum]
      _ ≤ _ := exp_le_exp.2 (by linarith)
  calc
    _ = ∑ j∈Ioc 0 H,∑ s∈P.powerset, if (∏p∈s,p) ∣ j then (∏p∈s,w p) else 0 :=
      sum_congr rfl fun j hj => expanded_loss hj
    _ = ∑ s∈P.powerset, ((H/(∏p∈s,p):ℕ):ℝ)*(∏p∈s,w p) := by
      rw [sum_comm];exact sum_congr rfl fun s _ => hcount s
    _ ≤ ∑ s∈P.powerset,(H:ℝ)*(∏p∈s,2/((p:ℝ)^2)) := sum_le_sum hterm
    _ = (H:ℝ)*(∏p∈P,(1+2/((p:ℝ)^2))) := by rw [←mul_sum,prod_one_add]
    _ ≤ _ := (mul_le_mul_of_nonneg_left heu (Nat.cast_nonneg H)).trans_eq (mul_comm ..)

theorem gapLoss_mul_le {a j : ℕ} (ha : 0<a) (hj : 0<j) :
    gapLoss (a*j) ≤ gapLoss a * gapLoss j := by
  unfold gapLoss
  rw [Nat.primeFactors_mul ha.ne' hj.ne',←Finset.prod_union_inter]
  apply le_mul_of_one_le_right (prod_nonneg fun _ _ => by positivity)
  exact one_le_prod fun p _ => le_add_of_nonneg_right (by positivity)

/-- A single absolute constant also works for every scaling a of the gap, with
the exact multiplicative loss gapLoss a. -/
theorem average_scaled_gap_loss :
    ∃ C : ℝ, 0<C ∧ ∀ a : ℕ, 0<a → ∀ H : ℕ, (∑ j∈Ioc 0 H,gapLoss (a*j)) ≤ gapLoss a*C*H := by
  obtain ⟨C,hC,h⟩ := average_gap_loss
  refine ⟨C,hC,?_⟩
  intro a ha H
  calc
    _ ≤ ∑ j∈Ioc 0 H,gapLoss a*gapLoss j := sum_le_sum fun j hj => gapLoss_mul_le ha (mem_Ioc.1 hj).1
    _ = gapLoss a*(∑ j∈Ioc 0 H,gapLoss j) := (mul_sum ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left (h H) ((by norm_num : (0:ℝ)≤1).trans (one_le_gapLoss a))).trans_eq
      (mul_assoc ..).symm

theorem average_even_gap_loss :
    ∃ C : ℝ, 0<C ∧ ∀ H : ℕ, (∑ j∈Ioc 0 H,gapLoss (2*j)) ≤ C*H := by
  obtain ⟨C,hC,h⟩ := average_scaled_gap_loss
  exact ⟨gapLoss 2*C,mul_pos (lt_of_lt_of_le zero_lt_one (one_le_gapLoss _)) hC,h 2 (by decide)⟩

end A399669.GapSelberg
#print axioms A399669.GapSelberg.average_gap_loss
#print axioms A399669.GapSelberg.average_scaled_gap_loss
#print axioms A399669.GapSelberg.average_even_gap_loss
