import Dec27SixthTrace

/-! An integral lattice on the section
    (v³+u³) X + (v³-u³) Y + 2u²v Z = 0.
The equation becomes diagonal after substituting x=uR-v²B. -/
namespace ThreeCubesResearch.SixthPlane

variable {D : Type*} [CommRing D]

def form (u v R B : D) := (u*R-v^2*B)^3+2*(v^6-u^6)*B^3

def Has (D : Type*) [CommRing D] (n u v : ℤ) : Prop :=
  ∃ R B : D, form (u:D) v R B=n

theorem parametric (u v R B : D) :
    (-u^2*B-v*R)^3+(-u^2*B+v*R)^3+(u*R+v^2*B)^3=form u v R B ∧
    (v^3+u^3)*(-u^2*B-v*R)+(v^3-u^3)*(-u^2*B+v*R)+2*u^2*v*(u*R+v^2*B)=0 := by
  unfold form
  constructor <;> ring

theorem integral {n u v : ℤ} (h : Has ℤ n u v) :
    SumOfThreeCubes.IsSumOfThreeCubes n := by
  obtain ⟨R,B,h⟩ := h
  simp only [Int.cast_id] at h
  exact ⟨-u^2*B-v*R,-u^2*B+v*R,u*R+v^2*B,((parametric u v R B).1.trans h).symm⟩

theorem of_diagonal {n u v : ℤ} (hu : IsUnit (u:D)) {x B : D}
    (e : x^3+((2*(v^6-u^6):ℤ):D)*B^3=n) : Has D n u v := by
  obtain ⟨R,hR⟩ := hu.dvd (a:=x+(v:D)^2*B)
  refine ⟨R,B,?_⟩
  push_cast at e
  unfold form
  rw [←hR,add_sub_cancel_right]
  exact e

theorem of_vertical {n u v : ℤ} {B : D}
    (e : ((v^6-2*u^6:ℤ):D)*B^3=n) : Has D n u v := by
  refine ⟨0,B,?_⟩
  unfold form
  push_cast at e
  linear_combination e

variable {p : ℕ} [Fact p.Prime] {n u v : ℤ}
open ResidualPadic ReciprocalPlane.Turn

theorem of_smooth (hu : (u:ZMod p)≠0) (e : Smooth (2*(v^6-u^6)) n p) :
    Has ℤ_[p] n u v := by
  obtain ⟨x,B,h⟩ := lift e
  exact of_diagonal (unit_of_res (by simpa using hu)) h

theorem of_cube (hp : p≠3) (hn : (n:ZMod p)≠0)
    (hc : ∃ x : ZMod p, x^3=n) (h : (u:ZMod p)≠0 ∨ (v:ZMod p)≠0) :
    Has ℤ_[p] n u v := by
  obtain ⟨x,hx⟩ := hc
  have hx' : x≠0 := by intro e;apply hn;rw [←hx,e];ring
  by_cases hu : (u:ZMod p)=0
  · have hv := h.resolve_left (not_not.mpr hu)
    let b := x/(v:ZMod p)^2
    have hb : b≠0 := div_ne_zero hx' (pow_ne_zero _ hv)
    have eq : (v:ZMod p)^6*b^3=n := by
      unfold b
      rw [←hx]
      field_simp
    have h3 : (3:ZMod p)≠0 := by
      simpa using prime_ne_zero (p:=p) (q:=3) (by decide) hp
    obtain ⟨B,hB⟩ := simple (p:=p) (v^6-2*u^6) (-n) b.val
      (by simp [hu,eq]) (by simpa [hu] using mul_ne_zero (mul_ne_zero h3 (pow_ne_zero 6 hv)) (pow_ne_zero 2 hb))
    exact of_vertical (B:=B) (by rw [Int.cast_neg,←sub_eq_add_neg] at hB;exact sub_eq_zero.mp hB)
  · obtain ⟨X,hX,_⟩ := cubic_lift hp n hx' hx
    exact of_diagonal (unit_of_res (by simpa using hu)) (x:=X) (B:=0) (by simp [hX])

end ThreeCubesResearch.SixthPlane
