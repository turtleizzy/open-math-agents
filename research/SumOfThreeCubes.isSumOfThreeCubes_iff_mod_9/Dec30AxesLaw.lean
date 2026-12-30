import Dec30AxesEdge

/-! Interpolation on a connected component forces one fixed linear law. -/
namespace ThreeCubesResearch.Axes

open Ladder Polynomial

variable {G : Site → Prop} {x y : Site} {t : ℕ} {F : Site → Slots t → Sample}

def LawAt (F : Site → Slots t → Sample) (P Q : ℚ[X]) (x : Site) :=
  ∃ R : Curve t, (∀ i, Fits R.P R.Q (F x i)) ∧ P*R.Q=R.P*Q

theorem LawAt.move {P Q : ℚ[X]} (d : Distinct (F x))
    (a : Overlap t (F x) (F y)) (b : LawAt F P Q x) : LawAt F P Q y := by
  obtain ⟨R,j,s⟩ := a
  obtain ⟨S,r,h⟩ := b
  have eq := cross d S R r j
  refine ⟨R,s,?_⟩
  apply mul_left_cancel₀ (ordinary d S r)
  linear_combination R.Q*h+Q*eq

theorem LawAt.point {P Q : ℚ[X]} (d : Distinct (F x)) (b : LawAt F P Q x) :
    ∃ i, Fits P Q (F x i) := by
  obtain ⟨R,v,w⟩ := b
  have u : ∃ i, R.Q.eval (dir (F x i))≠0 := by
    by_contra! bad
    exact ordinary d R v (many d (by have := R.right;omega) bad)
  obtain ⟨i,h⟩ := u
  exact ⟨i,pass w h (v i)⟩

theorem graph (gx : G x) (a : ∀ y, G y → Distinct (F y))
    (b : ∀ y z, G y → G z → Near y z → Overlap t (F y) (F z)) :
    ∃ P Q : ℚ[X], IsCoprime P Q ∧ Q≠0 ∧ ∀ y, G y → Linked G x y → ∃ i, Fits P Q (F y i) := by
  obtain ⟨R,w,_⟩ := b x x gx gx (by unfold Near;omega)
  let r : RatFunc ℚ := algebraMap _ _ R.P / algebraMap _ _ R.Q
  have e : LawAt F r.num r.denom x :=
    ⟨R,w,(RatFunc.num_mul_eq_mul_denom_iff (ordinary (a x gx) _ w)).mpr rfl⟩
  refine ⟨r.num,r.denom,r.isCoprime_num_denom,r.denom_ne_zero,fun y gy p => ?_⟩
  have h := p (LawAt F r.num r.denom) e
    (fun u v gu gv k l => l.move (a _ gu) (b u v gu gv k))
  exact h.point (a _ gy)

theorem law (gx : G x) (a : ∀ y, G y → Distinct (F y))
    (b : ∀ y z, G y → G z → Near y z → Overlap t (F y) (F z))
    (c : ∀ y, G y → ∀ i, IsCoprime (F y i).x (F y i).y)
    (s : ∀ K : ℤ, 0≤ K → ∃ y, G y ∧ Linked G x y ∧ ∀ i, K*sizeOut (F y i)< height (F y i)^2) :
    ∃ L U V : ℤ, 0< L ∧ ∀ y, G y → Linked G x y →
      ∃ i, L*(F y i).k=(F y i).g*(U*(F y i).x+V*(F y i).y) := by
  obtain ⟨P,Q,r,n,o⟩ := graph gx a b
  obtain ⟨l,q⟩ := low_degree r (by
    intro K w
    obtain ⟨y,gy,p,u⟩ := s K w
    obtain ⟨i,h⟩ := o y gy p
    exact ⟨F y i,(a y gy).nx _,(a y gy).gs _,c y gy _,h,u i⟩)
  obtain ⟨L,U,V,g,d⟩ := affine n l q
  refine ⟨L,U,V,g,fun y gy p => ?_⟩
  obtain ⟨i,h⟩ := o y gy p
  exact ⟨i,d _ ((a y gy).nx _) h⟩

#print axioms law

end ThreeCubesResearch.Axes
