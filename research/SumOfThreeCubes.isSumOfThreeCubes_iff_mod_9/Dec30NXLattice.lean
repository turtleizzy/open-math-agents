import Dec30NXBasis

/-! An explicit two-generator lattice for every primitive flag. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual

set_option maxHeartbeats 2000000

theorem cramer (u w z x : Vec ℤ) (h : dot z (cross u w)=1) :
    x = plus (plus (sc (dot x (cross w z)) u) (sc (dot x (cross z u)) w))
      (sc (dot x (cross u w)) z) := by
  simp only [dot,cross] at h
  apply Vec.ext <;> simp only [plus,sc,dot,cross]
  · linear_combination -x.r*h
  · linear_combination -x.s*h
  · linear_combination -x.t*h

theorem on_plane {n u w z : Vec ℤ} (h : Adapted n u w z) (x : Vec ℤ) :
    dot n x=0 ↔ ∃ a b : ℤ, x = plus (sc a u) (sc b w) := by
  constructor
  · intro g
    have q : dot x (cross u w)=0 := by
      rw [h.data] at g
      apply mul_left_cancel₀ h.nonzero
      simp only [dot,sc] at g ⊢
      linear_combination g
    have t := cramer u w z x h.orientation
    rw [q] at t
    refine ⟨dot x (cross w z),dot x (cross z u),?_⟩
    simpa [sc,plus] using t
  · rintro ⟨a,b,rfl⟩
    rw [h.data]
    simp only [dot,sc,cross,plus]
    ring

def wedge (a b : Eis) := a.re*b.im-a.im*b.re

theorem coeff_combo (v l : Vec Eis) (i j : ℤ) (u w : Vec ℤ) :
    coeff v l (plus (sc i u) (sc j w))=i*coeff v l u+j*coeff v l w := by
  simp only [linear_coeff,dot,plus,sc,liftInts,Int.cast_add,Int.cast_mul]
  ring

theorem lattice {v l : Vec Eis} {u w z : Vec ℤ}
    (hv : zeroLine v) (hl : dot l (dual v)=1)
    (hd : denominator v≠0) (hb : Adapted (normal v) u w z) :
    content (normal v)*wedge (coeff v l u) (coeff v l w) = -denominator v ∧
      ∀ p : Eis, Divides (denominator v) (triples v p) ↔
        ∃ i j : ℤ, p=i*coeff v l u+j*coeff v l w := by
  constructor
  · rw [wedge,re_coeff,im_coeff,re_coeff,im_coeff,
        _root_.mul_comm (dot (imRow v l) u),←cross_pair (reRow v l) (imRow v l) u w]
    have h := determinant hv hl hd
    rw [hb.data] at h
    simp only [dot,sc] at h ⊢
    linear_combination h
  · intro p
    rw [image hv hl hd]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,j,rfl⟩ := (on_plane hb _).mp hx
      exact ⟨i,j,coeff_combo v l i j u w⟩
    · rintro ⟨i,j,rfl⟩
      exact ⟨_,(on_plane hb _).mpr ⟨i,j,rfl⟩,coeff_combo v l i j u w⟩

#print axioms on_plane
#print axioms lattice

end ThreeCubesResearch.NX
