import Dec30NXDet

/-! Integral cofactors and the exact image in the coefficient plane. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary QuadraticAlgebra

set_option maxHeartbeats 2000000

section
variable {R : Type*} [CommRing R]

def diff (u v : Vec R) : Vec R := ⟨u.r-v.r,u.s-v.s,u.t-v.t⟩
def plus (u v : Vec R) : Vec R := ⟨u.r+v.r,u.s+v.s,u.t+v.t⟩

theorem cross_triple (x y r : Vec R) :
    cross (cross x y) r=diff (sc (dot r x) y) (sc (dot r y) x) := by
  apply Vec.ext <;> simp only [dot,cross,sc,diff] <;> ring

theorem linear_area {x y z r : Vec R} [IsDomain R] {d : R} (hd : d≠0)
    (ha : cross x y = sc (-d) z)
    (h₁ : dot r x=0) (h₂ : dot r y=d) :
    x=cross z r := by
  have h := cross_triple x y r
  rw [ha,h₁,h₂] at h
  apply Vec.ext <;> apply mul_left_cancel₀ hd
  · have q := congrArg Vec.r h
    simp only [cross,sc,diff] at q ⊢
    linear_combination q
  · have q := congrArg Vec.s h
    simp only [cross,sc,diff] at q ⊢
    linear_combination q
  · have q := congrArg Vec.t h
    simp only [cross,sc,diff] at q ⊢
    linear_combination q

end

theorem combine_coords (v : Vec Eis) (p : Eis) :
    triples v p = plus (sc p.re (triples v 1)) (sc p.im (triples v W)) := by
  have h (t : Eis) : trE (p*t) = p.re*trE (1*t)+p.im*trE (W*t) := by
    simp [trE,W,re_mul,im_mul]
    ring
  apply Vec.ext <;> simp only [triples,coord,plus,sc,h]

def transverse (v l : Vec Eis) (p : Eis) :=
  diff (sc p.re (imRow v l)) (sc p.im (reRow v l))

theorem cofactor {v l : Vec Eis} (u : zeroLine v) (hl : dot l (dual v)=1)
    (hd : denominator v≠0) (p : Eis) :
    triples v p = cross (normal v) (transverse v l p) := by
  have x : triples v 1 = cross (normal v) (imRow v l) := by
    apply linear_area hd (area_int u)
    · rw [im_chart u hl]; simp
    · rw [im_chart u hl]; simp [W]
  have y : triples v W = cross (normal v) (sc (-1) (reRow v l)) := by
    have a : cross (triples v W) (triples v 1) = sc (- -denominator v) (normal v) := by
      have g : cross (triples v W) (triples v 1) =
          sc (-1) (cross (triples v 1) (triples v W)) := by
        apply Vec.ext <;> simp only [cross,sc] <;> ring
      rw [g,area_int u]
      apply Vec.ext <;> simp only [sc] <;> ring
    apply linear_area (neg_ne_zero.mpr hd) a
    · have m := re_chart u hl W
      simp only [sc,dot,W] at m ⊢
      linear_combination -m
    · have m := re_chart u hl 1
      simp only [sc,dot,re_one] at m ⊢
      linear_combination -m
  rw [combine_coords v p,x,y]
  apply Vec.ext <;> simp only [cross,transverse,sc,diff,plus] <;> ring

theorem image {v l : Vec Eis} (u : zeroLine v) (hl : dot l (dual v)=1)
    (hd : denominator v≠0) (p : Eis) :
    Divides (denominator v) (triples v p) ↔
      ∃ x : Vec ℤ, dot (normal v) x=0 ∧ coeff v l x=p := by
  constructor
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩
    have e : triples v p = sc (denominator v) ⟨x,y,z⟩ := Vec.ext hx hy hz
    refine ⟨⟨x,y,z⟩,?_,?_⟩
    · have t : dot (normal v) (triples v p)=0 := by
        rw [cofactor u hl hd]
        simp only [dot,cross]
        ring
      rw [e] at t
      apply mul_left_cancel₀ hd
      simp only [dot,sc] at t ⊢
      linear_combination t
    · have t := coeff_chart u hl p
      rw [e,linear_coeff] at t
      rw [linear_coeff]
      apply mul_left_cancel₀ (Int.cast_ne_zero.mpr hd : (denominator v:Eis)≠0)
      simp only [dot,liftInts,sc,Int.cast_mul] at t ⊢
      linear_combination t
  · rintro ⟨x,hx,rfl⟩
    have g := cleared u (identify u hl hx)
    rw [g]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩

#print axioms combine_coords
#print axioms cofactor
#print axioms image

end ThreeCubesResearch.NX
