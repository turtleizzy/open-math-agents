import HBMTranslatedStrippedRoots
import HBMTranslatedCompositeBox

/-! Summed errors for cubic root lines after m is removed from both
coordinates. This is the small-common-divisor estimate in a primitive
coordinate sieve, before imposing the initial scalar progression. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedSmallDivisor
open scoped Classical
open Finset PrimeDenominatorForms HBMTranslatedRectangle HBMTranslatedCompositeBox
open HBMTranslatedCompositeIncidence HBMTranslatedStrippedRoots HBMTranslatedWeighted
open HBMTranslatedShortLines

structure Good (a b c d : ℤ) (Q : ℕ) (L : ℕ×ℕ) : Prop where
  squarefree : Squarefree L.1
  upper : L.1≤2*Q
  canonical : L.2<L.1
  leading : IsUnit (a:ZMod L.1)
  unit : IsUnit (L.2:ZMod L.1)
  root : (L.1:ℤ)∣form a b c d L.2 1

def common (m : ℕ) (L : ℕ×ℕ) : ℕ := Nat.gcd L.1 m

private theorem reduced_good {a b c d : ℤ} {Q m : ℕ} {L : ℕ×ℕ} (good : Good a b c d Q L) :
    let g := common m L
    let R := reduce g L
    0<R.1 ∧ R.1≤2*Q ∧ R.2<R.1 ∧ IsUnit (R.2:ZMod R.1) ∧ (R.1:ℤ)∣form a b c d R.2 1 := by
  let g := common m L
  let h := L.1/g
  have gq : g∣L.1 := Nat.gcd_dvd_left ..
  have qeq : L.1=g*h := (Nat.mul_div_cancel' gq).symm
  have hq : h∣L.1 := ⟨g,by rw [mul_comm];exact qeq⟩
  have hp : 0<h := Nat.pos_of_dvd_of_pos hq good.squarefree.ne_zero.bot_lt
  have R := ZMod.castHom hq (ZMod h)
  have un : IsUnit (L.2:ZMod h) := by simpa using good.unit.map R
  change 0<h ∧ h≤2*Q ∧ L.2%h<h ∧ IsUnit ((L.2%h:ℕ):ZMod h) ∧ (h:ℤ)∣form a b c d (L.2%h) 1
  refine ⟨hp,(Nat.div_le_self ..).trans good.upper,Nat.mod_lt _ hp,by simpa using un,?_⟩
  have dv : (h:ℤ)∣form a b c d L.2 1 :=
    (show (h:ℤ)∣(L.1:ℤ) by exact_mod_cast hq).trans good.root
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 dv
  simpa [form] using e

/-- Summing a nonnegative observable that depends only on the reduced
line costs at most τ(m)^3, uniformly in all the selected original lines. -/
theorem sum_reduced {a b c d : ℤ} {Q m : ℕ} (mp : 0 < m) (lines : Finset (ℕ×ℕ))
    (valid : ∀ L∈lines,Good a b c d Q L)
    (F : ℕ → ℕ×ℕ → ℝ) (nn : ∀ g L,0≤F g L) {U : ℝ} (up : 0≤U)
    (budget : ∀ g∈m.divisors,∑ R ∈ (lines.filter (fun L => common m L=g)).image (reduce g),F g R≤U) :
    ∑ L ∈ lines,F (common m L) (reduce (common m L) L)≤(m.divisors.card:ℝ)^3*U := by
  have into (L : ℕ×ℕ) (_ : L∈lines) : common m L∈m.divisors := Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right ..,mp.ne'⟩
  rw [←sum_fiberwise_of_maps_to into]
  calc
    _ ≤ ∑ _g ∈ m.divisors,(m.divisors.card:ℝ)^2*U := by
      apply sum_le_sum
      intro g hg
      let sub := lines.filter (fun L => common m L=g)
      let out := sub.image (reduce g)
      have card (R : ℕ×ℕ) (hr : R∈out) : (sub.filter (fun L => reduce g L=R)).card≤g.divisors.card^2 := by
        obtain ⟨L,hl,eq⟩ := mem_image.1 hr
        have split {J : ℕ×ℕ} (hj : J∈sub) : J.1=g*(J.1/g) := by
          have eqg := (mem_filter.1 hj).2
          have gd : g∣J.1 := eqg ▸ Nat.gcd_dvd_left J.1 m
          exact (Nat.mul_div_cancel' gd).symm
        have conv {J : ℕ×ℕ} (hj : J∈sub) (eqr : reduce g J=R) : J.1=g*R.1 :=
          (split hj).trans (congrArg (fun n => g*n) (congrArg Prod.fst eqr))
        have v := valid L (mem_filter.1 hl).1
        have lq := conv hl eq
        have gd : g∣L.1 := ⟨R.1,lq⟩
        have lead := v.leading.map (ZMod.castHom gd (ZMod g))
        apply fiber a b c d _ g R.1 R.2 (lq ▸ v.squarefree) (by simpa using lead)
        intro J hj
        obtain ⟨jb,je⟩ := mem_filter.1 hj
        have w := valid J (mem_filter.1 jb).1
        have e := conv jb je
        have hz := congrArg Prod.snd je
        change J.2%(J.1/g)=R.2 at hz
        have hq : J.1/g=R.1 := congrArg Prod.fst je
        exact ⟨e,e ▸ w.canonical,e ▸ w.root,hq ▸ hz⟩
      have same : ∑ L ∈ sub,F (common m L) (reduce (common m L) L)=∑ L ∈ sub,F g (reduce g L) := by
        apply sum_congr rfl
        intro L hl
        rw [(mem_filter.1 hl).2]
      rw [same,←sum_fiberwise_of_maps_to (t:=out) (fun L (hl : L∈sub) => mem_image_of_mem (reduce g) hl)]
      calc
        _ ≤ ∑ R ∈ out,(g.divisors.card:ℝ)^2*F g R := by
          apply sum_le_sum
          intro R hr
          calc
            _ = ∑ _J ∈ sub.filter (fun L => reduce g L=R),F g R := by
              apply sum_congr rfl
              exact fun _ hl => congrArg (F g) (mem_filter.1 hl).2
            _ = ((sub.filter (fun L => reduce g L=R)).card:ℝ)*F g R := by simp
            _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card R hr) (nn ..)
        _ = (g.divisors.card:ℝ)^2*∑ R ∈ out,F g R := (mul_sum ..).symm
        _ ≤ (m.divisors.card:ℝ)^2*U := by
          have mono : (g.divisors.card:ℝ) ≤ m.divisors.card := by
            exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd mp.ne' (Nat.mem_divisors.1 hg).1)
          exact (mul_le_mul_of_nonneg_left (budget g hg) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) mono 2) up)
    _ = _ := by simp;ring

/-- Uniform root-line discrepancy for each removed common divisor m. The
translations and rectangle sides may vary with both g and the reduced line. -/
theorem small_divisor_box {a b c d : ℤ} (ai : a≠0) (irr : Irreducible (polynomial a b c d))
    {Q m : ℕ} (mp : 0 < m) (lines : Finset (ℕ×ℕ)) (valid : ∀ L∈lines,Good a b c d Q L)
    (X Y : ℕ → ℕ×ℕ → ℕ) (v : ℕ → (R : ℕ×ℕ) → ZMod R.1) :
    ∑ L ∈ lines,(let g := common m L; let R := reduce g L; errorAt R (X g R) (Y g R) (v g R)) ≤
      (m.divisors.card:ℝ)^3*(2*(Q:ℝ)*divisorMax a b c d Q*(∑ n ∈ Icc 1 Q,1/(n:ℝ))^3) := by
  apply sum_reduced mp lines valid (fun g R => errorAt R (X g R) (Y g R) (v g R)) (fun _ _ => abs_nonneg _) (by positivity)
  intro g _
  apply composite_root_box ai irr _ _ (X g) (Y g) (v g)
  intro R hr
  obtain ⟨L,hl,rfl⟩ := mem_image.1 hr
  have eq := (mem_filter.1 hl).2
  rw [←eq]
  exact reduced_good (m:=m) (valid L (mem_filter.1 hl).1)
#print axioms sum_reduced
#print axioms small_divisor_box
end ThreeCubesResearch.HBMTranslatedSmallDivisor
