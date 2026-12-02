import HBMTranslatedCompositeIncidence

/-! Summed absolute errors for translated cubic unit-root lines over arbitrary
dyadic moduli, with an explicit divisor loss. -/
namespace ThreeCubesResearch.HBMTranslatedCompositeBox
open scoped Classical
open Finset HBMTranslatedCompositeIncidence HBMTranslatedDyadic HBMTranslatedRectangle PrimeDenominatorForms

noncomputable def axisWeight (g : ℕ) (z : ℤ) : ℝ := if (g:ℤ)∣z then 1/(z.natAbs:ℝ) else 0

private theorem axis_weight (Q : ℕ) {g : ℕ} (gp : 0<g) :
    ∑ z ∈ axis Q,axisWeight g z ≤ (1/(g:ℝ))*(2*∑ n ∈ Icc 1 Q,1/(n:ℝ)) := by
  let sub := (axis Q).filter (fun z => (g:ℤ)∣z)
  let red (z : ℤ) := z/(g:ℤ)
  have recover {z} (h : z∈sub) : (g:ℤ)*red z=z := Int.mul_ediv_cancel' (mem_filter.1 h).2
  have into {z} (h : z∈sub) : red z∈axis Q := by
    have e := recover h
    have base := (axis_iff _).1 (mem_filter.1 h).1
    have mag := congrArg Int.natAbs e
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at mag
    apply (axis_iff _).2
    exact ⟨fun z0 => base.1 (by rwa [z0,mul_zero,eq_comm] at e),
      (Nat.le_mul_of_pos_left _ gp).trans (mag ▸ base.2)⟩
  have inject : Set.InjOn red (sub:Set ℤ) := by
    intro x hx y hy he
    exact (recover hx).symm.trans ((congrArg (fun z => (g:ℤ)*z) he).trans (recover hy))
  unfold axisWeight
  rw [←sum_filter]
  calc
    _ = (1/(g:ℝ))*∑ z ∈ sub,1/((red z).natAbs:ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro z hz
      have m := congrArg Int.natAbs (recover hz)
      simp only [Int.natAbs_mul,Int.natAbs_natCast] at m
      rw [←m,Nat.cast_mul]
      ring
    _ = (1/(g:ℝ))*∑ z ∈ sub.image red,1/(z.natAbs:ℝ) := by rw [sum_image inject]
    _ ≤ (1/(g:ℝ))*∑ z ∈ axis Q,1/(z.natAbs:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨w,hw,rfl⟩ := mem_image.1 hz
        exact into hw
      · intros; positivity
    _ = _ := by rw [axis_sum]

private theorem divisibility_weight (Q : ℕ) {g : ℕ} (gp : 0<g) :
    ∑ w ∈ (axis Q ×ˢ axis Q), (if both g w then kernel w else 0)≤
      (1/(g:ℝ))^2*(2*∑ n ∈ Icc 1 Q,1/(n:ℝ))^2 := by
  have sep (w : ℤ×ℤ) : (if both g w then kernel w else 0)=axisWeight g w.1*axisWeight g w.2 := by
    by_cases hx : (g:ℤ)∣w.1 <;> by_cases hy : (g:ℤ)∣w.2 <;> simp [both,kernel,axisWeight,hx,hy]
  simp_rw [sep]
  rw [sum_product]
  simp_rw [←mul_sum]
  rw [←sum_mul,←sq,←mul_pow]
  apply pow_le_pow_left₀ _ (axis_weight Q gp) 2
  apply sum_nonneg
  intro z _
  unfold axisWeight
  split <;> positivity

/-- The genuine rectangle count, with independent side lengths and translations
at each label. The modulus is arbitrary, and only invertibility of the slope
is required. The exact bound for the divisor factor is in divisorMax_pow. -/
theorem composite_root_box {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    (lines : Finset (ℕ×ℕ)) {Q : ℕ}
    (good : ∀ L ∈ lines, 0<L.1 ∧ L.1≤2*Q ∧ L.2<L.1 ∧ IsUnit (L.2:ZMod L.1) ∧ (L.1:ℤ)∣form a b c d L.2 1)
    (X Y : ℕ×ℕ → ℕ) (shift : (L : ℕ×ℕ) → ZMod L.1) :
    ∑ L ∈ lines, |(rectangleCount (X L) (Y L) (L.2:ZMod L.1) (shift L):ℝ)-(X L:ℝ)*(Y L)/L.1|≤
      2*(Q:ℝ)*divisorMax a b c d Q*(∑ n ∈ Icc 1 Q,1/(n:ℝ))^3 := by
  let B := axis Q ×ˢ axis Q
  let D := divisorMax a b c d Q
  let H : ℝ := ∑ n ∈ Icc 1 Q,1/(n:ℝ)
  have localB (L : ℕ×ℕ) (hl : L∈lines) :
      |(rectangleCount (X L) (Y L) (L.2:ZMod L.1) (shift L):ℝ)-(X L:ℝ)*(Y L)/L.1|≤
        (Q:ℝ)/2*∑ w ∈ B,(if supports L w then kernel w else 0) := by
    obtain ⟨pos,hi,_,unit,_⟩ := good L hl
    let : NeZero L.1 := ⟨pos.ne'⟩
    apply rectangle_grid unit _ _ hi
    intro w he _
    apply (ZMod.intCast_eq_intCast_iff ..).1
    simpa only [Int.cast_mul,Int.cast_natCast] using he
  have count (w : ℤ×ℤ) (hw : w∈B) : ∑ L ∈ lines,(if supports L w then kernel w else 0)≤
      ∑ g ∈ Icc 1 Q,(g:ℝ)*D*(if both g w then kernel w else 0) := by
    let fiber := lines.filter (fun L => supports L w)
    have card := incidence ha irr fiber hw (by
      intro L hl
      obtain ⟨hl',onLine⟩ := mem_filter.1 hl
      obtain ⟨pos,_,lt,_,root⟩ := good L hl'
      exact ⟨pos,lt,root,onLine⟩)
    have lifted : (fiber.card:ℝ)≤ ∑ g ∈ Icc 1 Q,(if both g w then (g:ℝ)*D else 0) := by exact_mod_cast card
    rw [←sum_filter]
    calc
      _ = (fiber.card:ℝ)*kernel w := by simp [fiber]
      _ ≤ _ := (mul_le_mul_of_nonneg_right lifted (kernel_nonnegative w)).trans (le_of_eq (by
        rw [sum_mul]
        apply sum_congr rfl
        intro g _
        split <;> simp_all only [zero_mul,mul_zero]))
  have scale (g : ℕ) (hg : g∈Icc 1 Q) :
      (g:ℝ)*D*∑ w ∈ B,(if both g w then kernel w else 0)≤D*(2*H)^2*(1/(g:ℝ)) := by
    have gp := (mem_Icc.1 hg).1
    apply (mul_le_mul_of_nonneg_left (divisibility_weight Q gp) (by positivity : 0≤(g:ℝ)*D)).trans
    apply le_of_eq
    change _*((1/(g:ℝ))^2*(2*H)^2)=_
    have gn : (g:ℝ)≠0 := by exact_mod_cast (show g≠0 by omega)
    field_simp
  calc
    _ ≤ ∑ L ∈ lines,(Q:ℝ)/2*∑ w ∈ B,(if supports L w then kernel w else 0) := sum_le_sum localB
    _ = (Q:ℝ)/2*∑ w ∈ B,∑ L ∈ lines,(if supports L w then kernel w else 0) := by rw [←mul_sum,sum_comm]
    _ ≤ (Q:ℝ)/2*∑ w ∈ B,∑ g ∈ Icc 1 Q,(g:ℝ)*D*(if both g w then kernel w else 0) := by gcongr; exact count _ (by assumption)
    _ = (Q:ℝ)/2*∑ g ∈ Icc 1 Q,(g:ℝ)*D*∑ w ∈ B,(if both g w then kernel w else 0) := by
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ (Q:ℝ)/2*∑ g ∈ Icc 1 Q,D*(2*H)^2*(1/(g:ℝ)) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum scale) (by positivity)
    _ = _ := by rw [←mul_sum]; change _*(D*(2*H)^2*H)=2*(Q:ℝ)*D*H^3; ring
#print axioms composite_root_box
end ThreeCubesResearch.HBMTranslatedCompositeBox
