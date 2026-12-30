import Dec30NXStepSize

/-! Expanding a product of quadratic character weights over all subsets. -/

namespace ThreeCubesResearch.NX
open Polynomial Finset Function

set_option maxHeartbeats 2000000

namespace Step

variable {p r d : ℕ} [hp : Fact p.Prime] {ι : Type*}

noncomputable def weight (f : ι → (ZMod p)[X]) (s : Finset ι) (x : ZMod p) :=
  ∏ i ∈ s, (1+quadraticChar (ZMod p) ((f i).eval x))

theorem expansion (f : ι → (ZMod p)[X]) (s : Finset ι) :
    ∑ x : ZMod p, weight f s x =
      ∑ u ∈ s.powerset, totalChar (∏ i ∈ u, f i) := by
  unfold weight totalChar
  simp_rw [Finset.prod_one_add,eval_prod,map_prod]
  exact Finset.sum_comm

theorem weight_le (f : ι → (ZMod p)[X]) (s : Finset ι) (x : ZMod p) :
    weight f s x ≤ 2^s.card := by
  have l (i : ι) : 0 ≤ 1+quadraticChar (ZMod p) ((f i).eval x) ∧
      1+quadraticChar (ZMod p) ((f i).eval x) ≤ 2 := by
    by_cases b : (f i).eval x=0
    · simp [b]
    rcases quadraticChar_dichotomy b with j|j <;> rw [j] <;> omega
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun i _ => (l i).1) (fun i _ => (l i).2)

def Many (f : ι → (ZMod p)[X]) (s : Finset ι) (d : ℕ) : Prop :=
  ∀ u ⊆ s, u.Nonempty → (∏ i ∈ u, f i).natDegree ≤ d ∧ OddRoot (∏ i ∈ u, f i)

theorem weight_lower (h : cutoff r d<p) (f : ι → (ZMod p)[X]) (s : Finset ι)
    (w : s.card≤r) (j : Many f s d) :
    (p:ℤ) ≤ (scale r d:ℤ)*(∑ x : ZMod p, weight f s x) := by
  classical
  let C := (2+2*(d:ℤ))*p
  let t : ℤ := scale r d
  have c : 0≤C := by dsimp [C]; positivity
  have m : ∑ u ∈ s.powerset, ((if u=∅ then t*p else 0)-C) ≤
      ∑ u ∈ s.powerset, t*totalChar (∏ i ∈ u, f i) := by
    apply Finset.sum_le_sum
    intro u a
    rcases u.eq_empty_or_nonempty with e|e
    · subst u
      simp [totalChar,ZMod.card,c]
    obtain ⟨d₁,d₂⟩ := j u (mem_powerset.mp a) e
    rw [if_neg e.ne_empty,zero_sub]
    exact limited h _ d₁ d₂
  rw [expansion,Finset.mul_sum]
  apply le_trans _ m
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',if_pos (by simp),Finset.sum_const,
    Finset.card_powerset,nsmul_eq_mul]
  have y : (((2:ℕ)^s.card:ℕ):ℤ)≤(2:ℤ)^r := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) w
  have b := mul_le_mul_of_nonneg_right y c
  dsimp [t,scale,C] at *
  push_cast at *
  linarith only [b,c,mul_nonneg (show 0≤(2:ℤ)^r by positivity) c]

#print axioms weight_lower

end Step

end ThreeCubesResearch.NX
