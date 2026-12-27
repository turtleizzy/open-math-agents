import Dec26RSHesseLine
import Dec27SixthSmall

/-! Lifting on the planes through (1,1,-1) with split Hessian. -/
namespace ThreeCubesResearch.RaySufficiency.HesseLine
open ResidualPadic ReciprocalPlane.Turn

def Has (D : Type*) [CommRing D] (n u v : ℤ) : Prop :=
  ∃ k l : D, F (u:D) v k l=n

variable {D : Type*} [CommRing D] {n u v : ℤ}

theorem of_cube {a : D} (e : a^3=n) (u v : ℤ) : Has D n u v :=
  ⟨0,a,by simp [F,e]⟩

theorem reflect (h : Has D (-n) u v) : Has D n u v := by
  obtain ⟨k,l,h⟩ := h
  refine ⟨-k,-l,?_⟩
  rw [Int.cast_neg] at h
  unfold F at h ⊢
  linear_combination -h

theorem integral (h : Has ℤ n u v) : SumOfThreeCubes.IsSumOfThreeCubes n := by
  obtain ⟨k,l,e⟩ := h
  simp only [Int.cast_id] at e
  exact ⟨k*(v*(u+v))+l,k*(u*(u+v))+l,-k*(u-v)^2-l,
    ((level u v k l).trans e).symm⟩

theorem by_diagonal {D : Type*} [CommRing D] [IsDomain D]
    (hm : IsUnit ((m u v:ℤ):D)) {x l : D}
    (h : ((A u v:ℤ):D)*x^3-((B u v:ℤ):D)*l^3=((m u v:ℤ):D)*n) : Has D n u v := by
  obtain ⟨k,hk⟩ := hm.dvd (a:=x-2*l)
  refine ⟨k,l,?_⟩
  unfold m at hm h hk
  unfold A B at h
  push_cast at hm h hk
  apply mul_left_cancel₀ hm.ne_zero
  change m (u:D) v*F (u:D) v k l=m (u:D) v*n
  rw [diagonal]
  unfold m A B
  rw [←hk,sub_add_cancel]
  exact h

variable {p : ℕ} [Fact p.Prime]

theorem unit_cast {d : ℤ} (h : (d:ZMod p)≠0) : IsUnit (d:ℤ_[p]) :=
  unit_of_res (by simpa using h)

theorem by_smooth (ha : ((A u v:ℤ):ZMod p)≠0) (hm : ((m u v:ℤ):ZMod p)≠0)
    (h : Smooth (-B u v*A u v^2) (m u v*n*A u v^2) p) : Has ℤ_[p] n u v := by
  obtain ⟨x,l,e⟩ := lift h
  obtain ⟨y,hy⟩ := (unit_cast ha).dvd (a:=x)
  refine by_diagonal (unit_cast hm) (x:=y) (l:=l) ?_
  apply mul_left_cancel₀ (pow_ne_zero 2 (unit_cast ha).ne_zero)
  rw [hy] at e
  push_cast at e
  linear_combination e

theorem by_root (hp : p≠3) (hn : (n:ZMod p)≠0) (h : ∃ x : ZMod p, x^3=n)
    (u v : ℤ) : Has ℤ_[p] n u v := by
  obtain ⟨x,hx⟩ := h
  have h0 : x≠0 := by intro he;apply hn;rw [←hx,he];ring
  obtain ⟨a,ha,_⟩ := cubic_lift hp n h0 hx
  exact of_cube ha _ _

theorem by_regular (hp : 11≤p) (hn : (n:ZMod p)≠0)
    (ha : ((A u v:ℤ):ZMod p)≠0) (hb : ((B u v:ℤ):ZMod p)≠0)
    (hm : ((m u v:ℤ):ZMod p)≠0) : Has ℤ_[p] n u v := by
  refine by_smooth ha hm (regular hp ?_ ?_)
  · push_cast
    exact mul_ne_zero (neg_ne_zero.mpr hb) (pow_ne_zero _ ha)
  · push_cast
    exact mul_ne_zero (mul_ne_zero hm hn) (pow_ne_zero _ ha)

end ThreeCubesResearch.RaySufficiency.HesseLine
