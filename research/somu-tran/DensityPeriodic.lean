import Mathlib

namespace SomuTran.Density

/-- Counting function with the convention $0 ≤ n < X$. -/
noncomputable def propCount (R : ℕ → Prop) (X : ℕ) : ℕ := by
  classical
  exact ((Finset.range X).filter R).card

lemma propCount_eq (R : ℕ → Prop) [DecidablePred R] (X : ℕ) :
    propCount R X = ((Finset.range X).filter R).card := by
  unfold propCount
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

lemma propCount_compl (R : ℕ → Prop) (X : ℕ) :
    propCount R X + propCount (fun n => ¬R n) X = X := by
  classical
  rw [propCount_eq R X,propCount_eq (fun n => ¬R n) X]
  simpa only [Finset.card_range] using Finset.card_filter_add_card_filter_not (s:=Finset.range X) (p:=R)

/-- A fixed finite family of bad residues contributes at most one partial period
and the entire initial interval before the representation theorem is effective. -/
theorem periodic_exception_bound {R : ℕ → Prop} {W B : ℕ} (A : Finset ℕ)
    (hr : ∀ n, B ≤ n → n%W ∉ A → R n) (X : ℕ) :
    propCount (fun n => ¬R n) X ≤ B+(X/W+1)*A.card := by
  classical
  let f := fun z : ℕ × ℕ => W*z.1+z.2
  let T := (Finset.range (X/W+1)).product A
  have hsub : (Finset.range X).filter (fun n => ¬R n) ⊆ Finset.range B ∪ T.image f := by
    intro n hn
    obtain ⟨hX,hbad⟩ := Finset.mem_filter.mp hn
    have hlt := Finset.mem_range.mp hX
    apply Finset.mem_union.2
    by_cases hB : n < B
    · exact Or.inl (Finset.mem_range.2 hB)
    · have hA : n%W ∈ A := by
        by_contra hA
        exact hbad (hr n (by omega) hA)
      have hq := Nat.div_le_div_right (c:=W) hlt.le
      exact Or.inr (Finset.mem_image.2 ⟨(n/W,n%W),Finset.mem_product.2
        ⟨Finset.mem_range.2 (by omega),hA⟩,Nat.div_add_mod n W⟩)
  rw [propCount_eq]
  apply (Finset.card_le_card hsub).trans
  apply (Finset.card_union_le ..).trans
  simpa [T] using Nat.add_le_add_left (Finset.card_image_le (s:=T) (f:=f)) B

open Filter Topology in
/-- Fixed-period upper natural density estimate for exceptions. -/
theorem periodic_exception_density {R : ℕ → Prop} {W B : ℕ} (hW : 0 < W) (A : Finset ℕ)
    (hr : ∀ n, B ≤ n → n%W ∉ A → R n) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, (propCount (fun n => ¬R n) X : ℝ)/X ≤ (A.card:ℝ)/W+δ := by
  have hWr : 0 < (W:ℝ) := by exact_mod_cast hW
  obtain ⟨K,hK⟩ := exists_nat_gt (((B:ℝ)+A.card)/δ)
  filter_upwards [eventually_ge_atTop (K+1)] with X hX
  have hxr : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hbig : ((B:ℝ)+A.card) ≤ (X:ℝ)*δ := (div_le_iff₀ hδ).1
    (hK.le.trans (by exact_mod_cast (show K ≤ X by omega)))
  have hdivmul : ((X/W:ℕ):ℝ)*(W:ℝ) ≤ X := by exact_mod_cast Nat.div_mul_le_self X W
  have hdiv := (le_div_iff₀ hWr).2 hdivmul
  have hfin : (propCount (fun n => ¬R n) X : ℝ) ≤ B+(((X/W:ℕ):ℝ)+1)*A.card := by
    exact_mod_cast periodic_exception_bound A hr X
  have hscale := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ (A.card:ℝ))
  apply (div_le_iff₀ hxr).2
  calc
    _ ≤ (B:ℝ)+(A.card:ℝ)+((X:ℝ)/W)*A.card := by linarith
    _ ≤ (X:ℝ)*δ+((X:ℝ)/W)*A.card := by gcongr
    _ = _ := by ring

open Filter Topology in
/-- If arbitrarily small fractions of any chosen period contain all sufficiently large
exceptions, the natural density of the successes is one. -/
theorem density_one_from_periodic {R : ℕ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (W B : ℕ) (A : Finset ℕ),
      0 < W ∧ (A.card:ℝ) ≤ ε*W ∧ (∀ n, B ≤ n → n%W ∉ A → R n)) :
    Tendsto (fun X : ℕ => (propCount R X:ℝ)/X) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    let ε := (1-c)/3
    have hε : 0 < ε := by dsimp [ε];linarith
    obtain ⟨W,B,A,hW,hA,hr⟩ := h ε hε
    have hfrac : (A.card:ℝ)/W ≤ ε := (div_le_iff₀ (by exact_mod_cast hW)).2 hA
    filter_upwards [periodic_exception_density hW A hr hε,eventually_ge_atTop (1:ℕ)] with X hlow hX
    have hxr : 0 < (X:ℝ) := by exact_mod_cast hX
    have hcounts : (propCount R X:ℝ)+(propCount (fun n => ¬R n) X:ℝ)=X := by
      exact_mod_cast propCount_compl R X
    have htotal : (propCount R X:ℝ)/X+(propCount (fun n => ¬R n) X:ℝ)/X=1 := by
      rw [←add_div,hcounts,div_self hxr.ne']
    dsimp [ε] at *
    linarith
  · intro c hc
    filter_upwards [eventually_ge_atTop (1:ℕ)] with X hX
    have hxr : 0 < (X:ℝ) := by exact_mod_cast hX
    have hR : propCount R X ≤ X := by have := propCount_compl R X;omega
    exact ((div_le_one hxr).2 (by exact_mod_cast hR)).trans_lt hc

end SomuTran.Density

#print axioms SomuTran.Density.periodic_exception_bound
#print axioms SomuTran.Density.density_one_from_periodic
