import Dec27QuadSelect

/-! For p > 500, a smooth ordinary point on w³−ay³−3bwy−c=0
outside w=−y². We switch the direction of projection when b vanishes. -/
namespace ThreeCubesResearch.CubicStep.Quad
open Polynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime] {a b c w y u : ZMod p}

def exceptions (a b c : ZMod p) (π : ZMod p → ZMod p → ZMod p) :=
  ((sext (-1:ZMod p) (3*b-a) (-c)).roots.toFinset).image (fun y => π (-(y^2)) y)

theorem few (a b c : ZMod p) (π : ZMod p → ZMod p → ZMod p) :
    (exceptions a b c π).card≤6 :=
  Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (sext_deg _ _ _)))

theorem away {π : ZMod p → ZMod p → ZMod p}
    (h : u ∉ exceptions a b c π) (e : π w y=u)
    (f : w^3-a*y^3-3*b*w*y-c=0) : w+y^2≠0 := by
  intro he
  have hw := eq_neg_of_add_eq_zero_left he
  rw [hw] at e f
  apply h
  apply Finset.mem_image.mpr
  refine ⟨y,?_,e⟩
  rw [Multiset.mem_toFinset,mem_roots (leading _ _),IsRoot,sext_eval]
  linear_combination f

def Ordinary (a b c : ZMod p) : Prop :=
  ∃ w y : ZMod p, w^3-a*y^3-3*b*w*y-c=0 ∧ w+y^2≠0 ∧
    (3*w^2-3*b*y≠0 ∨ -3*a*y^2-3*b*w≠0)

theorem regular (hp : 500<p) (hb : b≠0) (hd : a*c-b^3≠0)
    (hac : a≠0 ∨ c≠0) : Ordinary a b c := by
  let B := 2*a*c-4*b^3
  have he : B^2-4*a^2*c^2≠0 := by
    rw [show B^2-4*a^2*c^2= -(2^4)*b^3*(a*c-b^3) by unfold B;ring]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (small hp).1))
      (pow_ne_zero _ hb)) hd
  obtain ⟨y,hy,ns⟩ := select hp he (hac.imp (pow_ne_zero _) (pow_ne_zero _))
    (exceptions a b c fun _ y => y) (few _ _ _ _)
  let P : Cubic (ZMod p) := ⟨1,0,-3*b*y,-a*y^3-c⟩
  have h : ¬IsSquare P.discr := by
    rw [show P.discr= -27*(a^2*y^6+B*y^3+c^2) by unfold Cubic.discr P B;dsimp;ring]
    exact ns
  obtain ⟨w,ew,dw⟩ := simple P one_ne_zero h
  dsimp [P] at ew dw
  have f : w^3-a*y^3-3*b*w*y-c=0 := by linear_combination ew
  exact ⟨w,y,f,away hy rfl f,Or.inl (fun e => dw (by linear_combination e))⟩

#print axioms regular
end
end ThreeCubesResearch.CubicStep.Quad
