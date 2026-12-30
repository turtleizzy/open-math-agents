import Dec30QCDrawDirections

/-! The two normalized squares take at least one twenty-fourth of all values. -/
namespace ThreeCubesResearch.QC

namespace Draw

open Finset

variable {p : ℕ} [Fact p.Prime]

def means (c : ZMod p) (d : ZMod p × ZMod p) :=
  (c^2*d.1^2,c^2*d.2^2)

def slopes (t c : ZMod p) := ((active t).image direction).image (means c)

theorem many_slopes (large : 30 ≤ p) {t c : ZMod p} (nz : t ≠ 0) (nc : c ≠ 0) :
    p^2 ≤ 24*(slopes t c).card := by
  have aux : ((active t).image direction).card ≤ 4*(slopes t c).card := by
    refine card_le_mul_card_image_of_maps_to (f:=means c)
      (fun _ e => mem_image_of_mem (means c) e) 4 ?_
    intro b _
    let r (s : ZMod p) := (Polynomial.nthRoots 2 (s/c^2)).toFinset
    have two (s : ZMod p) : (r s).card ≤ 2 :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
    have mem (x y : ZMod p) (e : c^2*x^2=y) : x ∈ r y := by
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_nthRoots (by decide : 0 < 2)).mpr
      exact (eq_div_iff (pow_ne_zero _ nc)).mpr ((mul_comm ..).trans e)
    refine le_trans (card_le_card (t:=r b.1 ×ˢ r b.2) ?_) ?_
    · intro d hd
      obtain ⟨e,f⟩ := Prod.mk.inj (mem_filter.mp hd).2
      exact mem_product.mpr ⟨mem _ _ e,mem _ _ f⟩
    rw [card_product]
    exact Nat.mul_le_mul (two _) (two _)
  linarith [active_many large t nz,triple_count t nz]

theorem get_slope {t c : ZMod p} {b : ZMod p × ZMod p} (h : b ∈ slopes t c) :
    ∃ x y z : ZMod p, x ≠ 0 ∧ y ≠ 0 ∧ x^3+y^3+z^3=t ∧
      c^2*x^2=b.1*z^2 ∧ c^2*y^2=b.2*z^2 := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  obtain ⟨x,hx,e⟩ := mem_image.mp hd
  obtain ⟨f,g,_⟩ := read_dir hx e
  obtain ⟨u,v,w,_⟩ := mem_filter.mp hx
  exact ⟨_,_,_,v,w,(mem_filter.mp u).2,by simp [f,means,mul_pow,mul_assoc],
    by simp [g,means,mul_pow,mul_assoc]⟩

#print axioms many_slopes
#print axioms get_slope

end Draw

end ThreeCubesResearch.QC
