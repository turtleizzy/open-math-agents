import HBMTranslatedComposite
import HBMTranslatedDyadic
import HBMTranslatedDivisorBound

/-! Composite-modulus cubic root-line incidence, including all imprimitive
Fourier modes. -/
namespace ThreeCubesResearch.HBMTranslatedCompositeIncidence
open scoped Classical
open Finset PrimeDenominatorForms HBMTranslatedShortLines HBMTranslatedComposite HBMTranslatedDyadic

def divisorMax (a b c d : ℤ) (Q : ℕ) : ℕ :=
  (axis Q ×ˢ axis Q).sup (fun w => (form a b c d w.1 w.2).natAbs.divisors.card)

theorem divisorMax_pow {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    (Q : ℕ) {k : ℕ} (hk : 0<k) :
    (divisorMax a b c d Q)^k≤(k^k)^(2^k)*(coeffSize a b c d*Q^3) := by
  classical
  let box := axis Q ×ˢ axis Q
  by_cases emp : box=∅
  · simp [divisorMax,←show box=axis Q ×ˢ axis Q from rfl,emp,zero_pow hk.ne']
  obtain ⟨w,hw,eq⟩ := Finset.exists_mem_eq_sup box (nonempty_iff_ne_empty.2 emp)
    (fun v : ℤ×ℤ => (form a b c d v.1 v.2).natAbs.divisors.card)
  change (_)^k≤_
  rw [show divisorMax a b c d Q=(form a b c d w.1 w.2).natAbs.divisors.card from eq]
  have hy := (axis_iff _).1 (mem_product.1 hw).2
  have nz := (Int.natAbs_pos.2 (nonzero_value (x:=w.1) ha irr hy.1)).ne'
  apply (HBMTranslatedDivisorBound.tau_pow nz hk).trans
  apply Nat.mul_le_mul_left
  apply (value_bound _ _ _ _ w).trans
  gcongr
  exact max_le ((axis_iff _).1 (mem_product.1 hw).1).2 hy.2

def supports (L : ℕ×ℕ) (w : ℤ×ℤ) : Prop := w.1 ≡ (L.2:ℤ)*w.2 [ZMOD (L.1:ℤ)]
def both (g : ℕ) (w : ℤ×ℤ) : Prop := (g:ℤ)∣w.1 ∧ (g:ℤ)∣w.2

theorem incidence {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    {Q : ℕ} (lines : Finset (ℕ×ℕ)) {w : ℤ×ℤ} (hw : w∈axis Q ×ˢ axis Q)
    (good : ∀ L ∈ lines,0<L.1 ∧ L.2<L.1 ∧ (L.1:ℤ)∣form a b c d L.2 1 ∧ supports L w) :
    lines.card ≤ ∑ g ∈ Icc 1 Q,(if both g w then g*divisorMax a b c d Q else 0) := by
  classical
  let G (L : ℕ×ℕ) := Int.gcd w.2 (L.1:ℤ)
  have bx := (axis_iff _).1 (mem_product.1 hw).1
  have by' := (axis_iff _).1 (mem_product.1 hw).2
  have into {L} (hl : L∈lines) : G L∈Icc 1 Q := by
    have pos : 0<G L := Int.gcd_pos_of_ne_zero_left _ by'.1
    have div : G L∣w.2.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr (Int.gcd_dvd_left w.2 (L.1:ℤ))
    exact mem_Icc.2 ⟨pos,(Nat.le_of_dvd (Int.natAbs_pos.2 by'.1) div).trans by'.2⟩
  have fiber (g : ℕ) (hg : g∈Icc 1 Q) :
      (lines.filter (fun L => G L=g)).card ≤ if both g w then g*divisorMax a b c d Q else 0 := by
    let sub := lines.filter (fun L => G L=g)
    by_cases emp : sub=∅
    · change sub.card≤_
      simp [emp]
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.2 emp
    let u := w.1/(g:ℤ)
    let v := w.2/(g:ℤ)
    have can {L} (hl : L∈sub) :
        0<g ∧ 0<L.1/g ∧ L.1=g*(L.1/g) ∧ w.1=g*u ∧ w.2=g*v ∧
          Int.gcd v ((L.1/g:ℕ):ℤ)=1 ∧ u ≡ (L.2:ℤ)*v [ZMOD ((L.1/g:ℕ):ℤ)] := by
      obtain ⟨hl',eq⟩ := mem_filter.1 hl
      obtain ⟨qp,_,_,sp⟩ := good L hl'
      have E := canonical qp sp
      change Int.gcd w.2 (L.1:ℤ)=g at eq
      dsimp only at E
      rw [eq] at E
      exact E
    obtain ⟨gp,_,_,gu,gv,_,_⟩ := can hi
    have bs : both g w := ⟨⟨u,gu⟩,⟨v,gv⟩⟩
    rw [if_pos bs]
    have red {z z₀ : ℤ} (zbase : z≠0 ∧ z.natAbs≤Q) (e : z=(g:ℤ)*z₀) : z₀∈axis Q := by
      rw [axis_iff]
      have nz : z₀≠0 := by rintro rfl; exact zbase.1 (by simpa only [mul_zero] using e)
      have mag := congrArg Int.natAbs e
      simp only [Int.natAbs_mul,Int.natAbs_natCast] at mag
      exact ⟨nz,(Nat.le_mul_of_pos_left _ gp).trans (mag ▸ zbase.2)⟩
    have ur := red bx gu
    have vr := red by' gv
    have nz := nonzero_value (x:=u) ha irr ((axis_iff _).1 vr).1
    apply (fixed_g_labels nz sub (by
      intro L hl
      obtain ⟨_,qp,qeq,_,_,cop,line⟩ := can hl
      obtain ⟨_,lt,root,_⟩ := good L (mem_filter.1 hl).1
      exact ⟨qp,qeq,lt,root,cop,line⟩)).trans
    apply Nat.mul_le_mul_left
    exact le_sup (s:=axis Q ×ˢ axis Q) (f:=fun w : ℤ×ℤ => (form a b c d w.1 w.2).natAbs.divisors.card)
      (b:=(u,v)) (mem_product.2 ⟨ur,vr⟩)
  calc
    _ = ∑ g ∈ Icc 1 Q,(lines.filter (fun L => G L=g)).card :=
      card_eq_sum_card_fiberwise (fun _ hi => into hi)
    _ ≤ _ := sum_le_sum fiber

#print axioms divisorMax_pow
#print axioms incidence
end ThreeCubesResearch.HBMTranslatedCompositeIncidence
