import HBMTranslatedIdealCounting

/-! Refining two ideal divisors into one ordered quadruple of integral
nonzero factors, the algebraic step in the divisor second moment. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedIdealRefinement
open Finset HBMTranslatedIdealCounting NumberField
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

abbrev Quad (K : Type*) [Field K] [NumberField K] := (NZ K × NZ K) × (NZ K × NZ K)

def prod (w : Quad K) : NZ K := (w.1.1*w.1.2)*(w.2.1*w.2.2)
def rows (w : Quad K) : NZ K × NZ K := (w.1.1*w.1.2,w.1.1*w.2.1)

theorem norm_mul (I J : NZ K) : norm K (I*J)=norm K I*norm K J :=
  map_mul Ideal.absNorm _ _

omit [NumberField K] in
private theorem nonzero {a b : Ideal (𝓞 K)} (e : a*b≠0) : a≠0 ∧ b≠0 := by
  constructor <;> intro h <;> simp [h] at e

theorem refinement (I J L : NZ K) (j : J.val∣I.val) (l : L.val∣I.val) :
    ∃ w : Quad K,prod w=I ∧ rows w=(J,L) := by
  obtain ⟨D,d⟩ := l
  have div : J.val∣L.val*D := d ▸ j
  obtain ⟨a,b,ha,hb,ej⟩ := exists_dvd_and_dvd_of_dvd_mul div
  obtain ⟨c,el⟩ := ha
  obtain ⟨t,ed⟩ := hb
  have lpos := nonzero (el ▸ nonZeroDivisors.coe_ne_zero L)
  have dpos := (nonzero (d ▸ nonZeroDivisors.coe_ne_zero I)).2
  have tpos := nonzero (ed ▸ dpos)
  let A : NZ K := ⟨a,mem_nonZeroDivisors_iff_ne_zero.2 lpos.1⟩
  let B : NZ K := ⟨b,mem_nonZeroDivisors_iff_ne_zero.2 tpos.1⟩
  let C : NZ K := ⟨c,mem_nonZeroDivisors_iff_ne_zero.2 lpos.2⟩
  let T : NZ K := ⟨t,mem_nonZeroDivisors_iff_ne_zero.2 tpos.2⟩
  refine ⟨((A,B),(C,T)),Subtype.ext ?_,Prod.ext (Subtype.ext ej.symm) (Subtype.ext el.symm)⟩
  change a*b*(c*t)=I.val
  rw [d,el,ed]; ac_rfl

variable (K)
def divs (I : NZ K) : Finset (NZ K) := by
  classical
  exact (below K (norm K I)).filter (fun J => J.val∣I.val)

theorem mem_divs (I J : NZ K) : J∈divs K I ↔ J.val∣I.val := by
  classical
  change J∈(below K (norm K I)).filter _ ↔ _
  rw [mem_filter,mem_below]
  exact ⟨And.right,fun h => ⟨Nat.le_of_dvd (positive I)
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.1 h)),h⟩⟩

def space (V : ℕ) : Finset (Quad K) := by
  classical
  let L := below K V
  exact (((L×ˢL)×ˢ(L×ˢL)):Finset (Quad K)).filter fun w => norm K (prod w)≤V

private theorem mem_space {V} (w : Quad K) (h : norm K (prod w)≤V) : w∈space K V := by
  classical
  have nw : norm K (prod w)=(norm K w.1.1*norm K w.1.2)*(norm K w.2.1*norm K w.2.2) := by
    simp only [prod,norm_mul]
  have pos := positive (prod w)
  have ds (a : ℕ) (ha : a∣norm K (prod w)) : a≤V := (Nat.le_of_dvd pos ha).trans h
  have b1 := dvd_mul_right (norm K w.1.1) (norm K w.1.2)
  have b2 := dvd_mul_left (norm K w.1.2) (norm K w.1.1)
  have b3 := dvd_mul_right (norm K w.2.1) (norm K w.2.2)
  have b4 := dvd_mul_left (norm K w.2.2) (norm K w.2.1)
  apply mem_filter.2 ⟨mem_product.2 ⟨mem_product.2 ⟨?_,?_⟩,mem_product.2 ⟨?_,?_⟩⟩,h⟩ <;>
    apply (mem_below _).2 <;> apply ds <;> rw [nw]
  · exact dvd_mul_of_dvd_left b1 _
  · exact dvd_mul_of_dvd_left b2 _
  · exact dvd_mul_of_dvd_right b3 _
  · exact dvd_mul_of_dvd_right b4 _

theorem refine_count (V : ℕ) : (∑ I ∈ below K V,(divs K I).card^2)≤(space K V).card := by
  classical
  have into (w) (hw : w∈space K V) : prod w∈below K V := (mem_below _).2 (mem_filter.1 hw).2
  rw [card_eq_sum_card_fiberwise into]
  apply sum_le_sum
  intro I hI
  let sub := (space K V).filter fun w => prod w=I
  have surj : divs K I ×ˢ divs K I ⊆ sub.image rows := by
    intro v hv
    obtain ⟨wj,wl⟩ := mem_product.1 hv
    obtain ⟨w,e,r⟩ := refinement I v.1 v.2 ((mem_divs K _ _).1 wj) ((mem_divs K _ _).1 wl)
    exact mem_image.2 ⟨w,mem_filter.2 ⟨mem_space K w (e ▸ (mem_below _).1 hI),e⟩,r⟩
  rw [sq,←card_product]
  exact (card_le_card surj).trans card_image_le

#print axioms refine_count
end ThreeCubesResearch.HBMTranslatedIdealRefinement
