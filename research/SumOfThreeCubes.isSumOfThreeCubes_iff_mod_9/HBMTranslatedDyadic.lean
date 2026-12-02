import HBMTranslatedIncidence
import HBMTranslatedRectangle
import Mathlib.NumberTheory.Harmonic.Bounds

/-! For prime moduli the completed root lines have a uniform summed absolute
box discrepancy of size Q(1+log Q)². -/
namespace ThreeCubesResearch.HBMTranslatedDyadic
open scoped Classical
open Finset HBMTranslatedIncidence HBMTranslatedShortLines HBMTranslatedRectangle

def axis (Q : ℕ) : Finset ℤ :=
  ((Icc 1 Q).image (fun n : ℕ => (n:ℤ))) ∪ ((Icc 1 Q).image (fun n : ℕ => -(n:ℤ)))

theorem axis_iff {Q : ℕ} (z : ℤ) : z∈axis Q ↔ z≠0 ∧ z.natAbs≤Q := by
  simp only [axis,mem_union,mem_image,mem_Icc]
  constructor
  · rintro (⟨n,⟨hn,hq⟩,rfl⟩|⟨n,⟨hn,hq⟩,rfl⟩) <;> simpa using And.intro (show n≠0 by omega) hq
  · rintro ⟨nz,bound⟩
    have hn := Int.natAbs_pos.2 nz
    rcases z.natAbs_eq with h|h
    · exact Or.inl ⟨_,⟨hn,bound⟩,by omega⟩
    · exact Or.inr ⟨_,⟨hn,bound⟩,by omega⟩

theorem axis_sum (Q : ℕ) :
    ∑ z ∈ axis Q,1/(z.natAbs:ℝ)=2*∑ n ∈ Icc 1 Q,1/(n:ℝ) := by
  unfold axis
  rw [sum_union]
  · rw [sum_image (by intro a _ b _ h; change (a:ℤ)=(b:ℤ) at h; exact_mod_cast h),sum_image (by intro a _ b _ h; change -(a:ℤ)= -(b:ℤ) at h; exact_mod_cast neg_inj.mp h)]
    simp [two_mul]
  · rw [Finset.disjoint_left]
    intro z front back
    obtain ⟨i,hi,e⟩ := mem_image.1 front
    obtain ⟨j,hj,f⟩ := mem_image.1 back
    have := (mem_Icc.1 hi).1
    have := (mem_Icc.1 hj).1
    omega

noncomputable def kernel (v : ℤ×ℤ) : ℝ := (1/(v.1.natAbs:ℝ))*(1/(v.2.natAbs:ℝ))

theorem kernel_nonnegative (v : ℤ×ℤ) : 0≤kernel v := by unfold kernel; positivity

def rootLabel (a b c d : ℤ) (L : ℕ×ℕ) : Prop :=
  L.1.Prime ∧ L.2<L.1 ∧ (L.2:ZMod L.1)≠0 ∧
  (a:ZMod L.1)*(L.2:ZMod L.1)^3+(b:ZMod L.1)*(L.2:ZMod L.1)^2+
    (c:ZMod L.1)*(L.2:ZMod L.1)+(d:ZMod L.1)=0

theorem rectangle_grid {L : ℕ×ℕ} [NeZero L.1] {Q : ℕ} (unit : IsUnit (L.2:ZMod L.1))
    (test : ℤ×ℤ → Prop) (accept : ∀ v : ℤ×ℤ, (v.1:ZMod L.1)=(L.2:ZMod L.1)*(v.2:ZMod L.1) →
      (v.2:ZMod L.1)≠0 → test v)
    (upper : L.1≤2*Q) (X Y : ℕ) (b₀ : ZMod L.1) :
    |(rectangleCount X Y (L.2:ZMod L.1) b₀:ℝ)-(X:ℝ)*Y/L.1|≤
      (Q:ℝ)/2*(∑ v ∈ (axis Q ×ˢ axis Q),if test v then kernel v else 0) := by
  classical
  let r : ZMod L.1 := L.2
  let freq (t : ZMod L.1) : ℤ×ℤ := ((t*r).valMinAbs,t.valMinAbs)
  let modes : Finset (ZMod L.1) := univ.erase 0
  have member {t} (ht : t∈modes) : freq t ∈ axis Q ×ˢ axis Q := by
    have tn := (mem_erase.1 ht).1
    have tr := unit.mul_left_eq_zero.not.2 tn
    have a := ZMod.natAbs_valMinAbs_le (t*r)
    have b := ZMod.natAbs_valMinAbs_le t
    apply mem_product.2
    exact ⟨(axis_iff _).2 ⟨by simpa [freq,r] using tr,by dsimp [freq]; omega⟩,
      (axis_iff _).2 ⟨by simpa [freq] using tn,by dsimp [freq]; omega⟩⟩
  have witness {t} (ht : t∈modes) : test (freq t) := by
    apply accept
    · dsimp [freq,r]
      simp [mul_comm]
    · simpa [freq] using (mem_erase.1 ht).1
  have inj : Set.InjOn freq (modes:Set _) := by
    intro a _ b _ h
    exact ZMod.valMinAbs_inj.1 (congrArg Prod.snd h)
  let term (v : ℤ×ℤ) : ℝ := if test v then kernel v else 0
  have upperSum : (∑ t ∈ modes,weight r t)≤∑ v ∈ (axis Q ×ˢ axis Q),term v := by
    calc
      _ = ∑ t ∈ modes,term (freq t) := by
        apply sum_congr rfl
        intro t ht
        simp only [term,if_pos (witness ht),kernel,weight,freq]
        ring
      _ = ∑ v ∈ modes.image freq,term v := (sum_image inj).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro x hx
          obtain ⟨t,ht,rfl⟩ := mem_image.1 hx
          exact member ht
        · intro v _ _
          unfold term
          split <;> simp [kernel_nonnegative]
  calc
    _ ≤ (L.1:ℝ)/4*∑ t ∈ modes,weight r t := error_unit X Y unit b₀
    _ ≤ (Q:ℝ)/2*∑ v ∈ (axis Q ×ˢ axis Q),term v := by
      apply mul_le_mul _ upperSum _ (by positivity)
      · have hh : (L.1:ℝ)≤2*Q := by exact_mod_cast upper
        linarith
      · apply sum_nonneg; intro t _; unfold weight; positivity

private theorem local_bound {a b c d : ℤ} {L : ℕ×ℕ} {Q : ℕ} (root : rootLabel a b c d L)
    (upper : L.1≤2*Q) (X Y : ℕ) (b₀ : ZMod L.1) :
    |(rectangleCount X Y (L.2:ZMod L.1) b₀:ℝ)-(X:ℝ)*Y/L.1|≤
      (Q:ℝ)/2*(∑ v ∈ (axis Q ×ˢ axis Q),if Witness a b c d L v then kernel v else 0) := by
  let : Fact L.1.Prime := ⟨root.1⟩
  exact rectangle_grid (isUnit_iff_ne_zero.2 root.2.2.1) _ (fun _ onLine nonzero =>
    ⟨root.1,root.2.1,root.2.2.2,onLine,nonzero⟩) upper X Y b₀

/-- Sum over the distinct prime-root labels in an arbitrary subcollection.
The starting residues and the two side lengths can vary independently
with the label. -/
theorem prime_root_box {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (PrimeDenominatorForms.polynomial a b c d))
    (lines : Finset (ℕ×ℕ)) {Q : ℕ} (hq : 1<Q) (coef : coeffSize a b c d<Q)
    (good : ∀ L ∈ lines,rootLabel a b c d L ∧ Q ≤ L.1 ∧ L.1 ≤ 2*Q)
    (X Y : ℕ×ℕ → ℕ) (shift : (L : ℕ×ℕ) → ZMod L.1) :
    ∑ L ∈ lines, |(rectangleCount (X L) (Y L) (L.2:ZMod L.1) (shift L):ℝ)-(X L:ℝ)*(Y L)/L.1|≤
      6*(Q:ℝ)*(∑ n ∈ Icc 1 Q,1/(n:ℝ))^2 := by
  classical
  let box := axis Q ×ˢ axis Q
  have fiber (v : ℤ×ℤ) (hv : v∈box) : ∑ L ∈ lines,(if Witness a b c d L v then kernel v else 0)≤3*kernel v := by
    let selected := lines.filter (fun L => Witness a b c d L v)
    have vh : height v≤Q := max_le ((axis_iff _).1 (mem_product.1 hv).1).2
      ((axis_iff _).1 (mem_product.1 hv).2).2
    have count := three_labels ha irr selected hq coef vh
      (fun L hl => (mem_filter.1 hl).2) (fun L hl => (good L (mem_filter.1 hl).1).2.1)
    rw [←sum_filter]
    simpa [selected] using mul_le_mul_of_nonneg_right (by exact_mod_cast count : (selected.card:ℝ)≤3) (kernel_nonnegative v)
  calc
    _ ≤ ∑ L ∈ lines,(Q:ℝ)/2*∑ v ∈ box,(if Witness a b c d L v then kernel v else 0) := by
      apply sum_le_sum
      intro L hl
      exact local_bound (good L hl).1 (good L hl).2.2 _ _ _
    _ = (Q:ℝ)/2*∑ v ∈ box,∑ L ∈ lines,(if Witness a b c d L v then kernel v else 0) := by rw [←mul_sum,sum_comm]
    _ ≤ (Q:ℝ)/2*∑ v ∈ box,3*kernel v := by gcongr; exact fiber _ (by assumption)
    _ = _ := by
      rw [←mul_sum]
      dsimp only [box,kernel]
      rw [sum_product]
      simp_rw [←mul_sum]
      rw [←sum_mul,axis_sum]
      ring
theorem prime_root_box_log {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (PrimeDenominatorForms.polynomial a b c d))
    (lines : Finset (ℕ×ℕ)) {Q : ℕ} (hq : 1<Q) (coef : coeffSize a b c d<Q)
    (good : ∀ L ∈ lines,rootLabel a b c d L ∧ Q ≤ L.1 ∧ L.1 ≤ 2*Q)
    (X Y : ℕ×ℕ → ℕ) (shift : (L : ℕ×ℕ) → ZMod L.1) :
    ∑ L ∈ lines, |(rectangleCount (X L) (Y L) (L.2:ZMod L.1) (shift L):ℝ)-(X L:ℝ)*(Y L)/L.1|≤
      6*(Q:ℝ)*(1+Real.log Q)^2 := by
  apply (prime_root_box ha irr lines hq coef good X Y shift).trans
  have H : (∑ n ∈ Icc 1 Q,1/(n:ℝ))≤1+Real.log Q := by
    simpa only [one_div,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log Q
  gcongr

#print axioms prime_root_box
#print axioms prime_root_box_log
end ThreeCubesResearch.HBMTranslatedDyadic
