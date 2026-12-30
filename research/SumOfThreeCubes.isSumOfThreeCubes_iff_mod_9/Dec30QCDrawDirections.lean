import Dec30QCDrawCount

/-! Many projective directions occur at every nonzero level over sufficiently large prime fields. -/
namespace ThreeCubesResearch.QC

namespace Draw

open Finset

variable {p : ℕ} [Fact p.Prime]

def active (t : ZMod p) :=
  (Fiber t).filter fun x => x.1.1 ≠ 0 ∧ x.1.2 ≠ 0 ∧ x.2 ≠ 0

theorem active_many (large : 30 ≤ p) (t : ZMod p) (nz : t ≠ 0) :
    p^2 ≤ 2*(active t).card := by
  let P := univ.filter fun v : ZMod p × ZMod p => v.1^3+v.2^3=t
  let A (v : ZMod p × ZMod p) : Triple p := ((0,v.1),v.2)
  let B (v : ZMod p × ZMod p) : Triple p := ((v.1,0),v.2)
  let C (v : ZMod p × ZMod p) : Triple p := ((v.1,v.2),0)
  have incl : Fiber t ⊆ active t ∪ P.image A ∪ P.image B ∪ P.image C := by
    rintro ⟨⟨x,y⟩,z⟩ e
    have hit : x^3+y^3+z^3=t := (mem_filter.mp e).2
    simp only [mem_union]
    by_cases hx : x=0
    · exact Or.inl (Or.inl (Or.inr (mem_image.mpr ⟨(y,z),by simpa [P,hx] using hit,by simp [A,hx]⟩)))
    by_cases hy : y=0
    · exact Or.inl (Or.inr (mem_image.mpr ⟨(x,z),by simpa [P,hy] using hit,by simp [B,hy]⟩))
    by_cases hz : z=0
    · exact Or.inr (mem_image.mpr ⟨(x,y),by simpa [P,hz] using hit,by simp [C,hz]⟩)
    exact Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨e,hx,hy,hz⟩)))
  have k (f : ZMod p × ZMod p → Triple p) : (P.image f).card ≤ 3*p :=
    card_image_le.trans (pair_bound t)
  have e := (card_le_card incl).trans (card_union_le _ _)
  linarith [k A,k B,k C,massive large t nz,card_union_le (active t) (P.image A),
    card_union_le (active t ∪ P.image A) (P.image B)]

def direction (x : Triple p) : ZMod p × ZMod p := (x.1.1/x.2,x.1.2/x.2)

theorem read_dir {x : Triple p} {t : ZMod p} (h : x ∈ active t)
    {d : ZMod p × ZMod p} (e : direction x=d) :
    x.1.1=d.1*x.2 ∧ x.1.2=d.2*x.2 ∧ (d.1^3+d.2^3+1)*x.2^3=t := by
  obtain ⟨f,_,_,nz⟩ := mem_filter.mp h
  have hit := (mem_filter.mp f).2
  obtain ⟨i,j⟩ := Prod.mk.inj e
  have a := (div_eq_iff nz).mp i
  have b := (div_eq_iff nz).mp j
  refine ⟨a,b,?_⟩
  rw [a,b] at hit
  linear_combination hit

theorem triple_count (t : ZMod p) (nz : t ≠ 0) :
    (active t).card ≤ 3*((active t).image direction).card := by
  refine card_le_mul_card_image_of_maps_to (fun x hx => mem_image_of_mem direction hx) 3 ?_
  intro d hd
  obtain ⟨x,hx,e⟩ := mem_image.mp hd
  have u : d.1^3+d.2^3+1 ≠ 0 := by
    intro z
    have r := (read_dir hx e).2.2
    rw [z,zero_mul] at r
    exact nz r.symm
  apply from_roots _ Prod.snd (by decide : 0 < 3) (t/(d.1^3+d.2^3+1))
  · intro y hy
    obtain ⟨g,j⟩ := mem_filter.mp hy
    exact (eq_div_iff u).mpr ((mul_comm ..).trans (read_dir g j).2.2)
  · intro y hy z hz w
    obtain ⟨f,g⟩ := mem_filter.mp hy
    obtain ⟨r,s⟩ := mem_filter.mp hz
    exact Prod.ext (Prod.ext (by rw [(read_dir f g).1,(read_dir r s).1,w])
      (by rw [(read_dir f g).2.1,(read_dir r s).2.1,w])) w

#print axioms active_many
#print axioms triple_count

end Draw

end ThreeCubesResearch.QC
