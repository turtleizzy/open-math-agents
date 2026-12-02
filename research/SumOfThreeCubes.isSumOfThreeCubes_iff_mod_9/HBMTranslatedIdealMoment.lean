import HBMTranslatedIdealRefinement
import HBMTranslatedIdealHarmonic

/-! Unconditional squared divisor moment over the nonzero integral ideals
of any number field. This gives the coefficient mean-square input used in
the large-denominator Type II estimate. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedIdealMoment
open Finset HBMTranslatedIdealCounting HBMTranslatedIdealRefinement HBMTranslatedIdealHarmonic
variable (K : Type*) [Field K] [NumberField K]

theorem fourth_count (C : ℝ) (cp : 0≤C) (bound : ∀ n : ℕ,(below K n).card≤C*n) (V : ℕ) :
    ((space K V).card:ℝ)≤ C*V*(∑ I ∈ below K V,1/(norm K I:ℝ))^3 := by
  classical
  let L := below K V
  let wt (a : NZ K) : ℝ := 1/(norm K a:ℝ)
  let F (a b c d : NZ K) : ℝ := if norm K a*norm K b*norm K c*norm K d≤V then 1 else 0
  have expand : ((space K V).card:ℝ)=∑ a ∈ L,∑ b ∈ L,∑ c ∈ L,∑ d ∈ L,F a b c d := by
    change (((((L×ˢL)×ˢ(L×ˢL)):Finset (Quad K)).filter (fun w => norm K (prod w)≤V)).card:ℝ)=_
    rw [← nsmul_one (A:=ℝ) _,←sum_const, sum_filter]
    rw [sum_product]
    simp_rw [sum_product]
    simp only [F,prod,HBMTranslatedIdealRefinement.norm_mul,Nat.mul_assoc]
  have slice (a b c : NZ K) : (∑ d ∈ L,F a b c d)≤C*V*wt a*wt b*wt c := by
    let m := norm K a*norm K b*norm K c
    have mp : 0<m := Nat.mul_pos (Nat.mul_pos (positive a) (positive b)) (positive c)
    let sub := L.filter (fun d => m*norm K d≤V)
    have incl : sub⊆below K (V/m) := by
      intro d dh
      apply (mem_below d).2
      exact (Nat.le_div_iff_mul_le mp).2 (by simpa [Nat.mul_comm] using (mem_filter.1 dh).2)
    have er : (V/m:ℕ)≤(V:ℝ)/m := by
      apply (le_div_iff₀ (by exact_mod_cast mp : (0:ℝ)<m)).2
      exact_mod_cast Nat.div_mul_le_self V m
    calc
      _ = (sub.card:ℝ) := by
        dsimp only [sub,m,F];rw [←sum_filter];simp
      _ ≤ ((below K (V/m)).card:ℝ) := by exact_mod_cast card_le_card incl
      _ ≤ C*(V/m:ℕ) := bound _
      _ ≤ C*((V:ℝ)/m) := mul_le_mul_of_nonneg_left er cp
      _ = _ := by dsimp only [m,wt];push_cast;ring
  rw [expand]
  calc
    _ ≤ ∑ a ∈ L,∑ b ∈ L,∑ c ∈ L,C*V*wt a*wt b*wt c := by
      apply sum_le_sum;intro a _
      apply sum_le_sum;intro b _
      exact sum_le_sum (fun c _ => slice a b c)
    _ = C*V*(∑ a ∈ L,wt a)^3 := by
      symm
      calc
        _ = C*V*(∑ a ∈ L,wt a)*(∑ a ∈ L,wt a)*(∑ a ∈ L,wt a) := by ring
        _ = _ := by
          simp only [mul_sum,sum_mul]
          apply sum_congr rfl;intro i _
          apply sum_congr rfl;intro j _
          apply sum_congr rfl;intro k _
          ring

theorem second_moment :
    ∃ C : ℝ,0≤C ∧ ∀ V : ℕ,
      (∑ I ∈ below K V,((divs K I).card:ℝ)^2)≤ C*V*((Nat.log 2 V:ℝ)+1)^3 := by
  obtain ⟨C,cp,count⟩ := counting K
  refine ⟨8*C^4,by positivity,?_⟩
  intro V
  have first : (∑ I ∈ below K V,((divs K I).card:ℝ)^2)≤(space K V).card := by
    exact_mod_cast refine_count K V
  apply first.trans ((fourth_count K C cp count V).trans _)
  calc
    _ ≤ C*V*(2*C*((Nat.log 2 V:ℝ)+1))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
      exact reciprocal K C count V
    _ = _ := by ring

#print axioms second_moment
end ThreeCubesResearch.HBMTranslatedIdealMoment
