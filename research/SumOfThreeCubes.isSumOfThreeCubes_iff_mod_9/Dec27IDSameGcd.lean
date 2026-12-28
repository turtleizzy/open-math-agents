import Dec27IDSameScale

/-! Exact prescribed overlap of the two reduced denominators.
The definition uses divisors of every common clearing multiplier
of the three coordinates of each mark. -/
namespace ThreeCubesResearch.ID.Same
open HardQuadraticSecant (Mark)
open MixedResolventChord (A B d r)

structure Primitive (a u b c j n x y z : ℤ) : Prop extends Scale a u b c j n x y z where
  ub : IsCoprime (3*u*a^3) b
  uc : IsCoprime u c

def clears (P : Mark ℤ) (m : ℤ) : Prop :=
  P.den∣m*P.x ∧ P.den∣m*P.y ∧ P.den∣m*P.z

def common (P Q : Mark ℤ) (b : ℤ) : Prop :=
  ∀ a : ℤ, ((∀ m, clears P m → a∣m) ∧ (∀ m, clears Q m → a∣m)) ↔ a∣b

variable {a u b c j n x y z m : ℤ} {P : Mark ℤ}

private theorem den_clears (P : Mark ℤ) : clears P P.den :=
  ⟨dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩

private theorem need (hd : b∣P.den)
    (hc : IsCoprime (P.x^2-P.x*P.y+P.y^2) b) (hm : clears P m) : b∣m := by
  apply hc.symm.dvd_of_dvd_mul_right
  obtain ⟨i,hi⟩ := dvd_trans hd hm.1
  obtain ⟨j,hj⟩ := dvd_trans hd hm.2.1
  exact ⟨(P.x-P.y)*i+P.y*j,by linear_combination (P.x-P.y)*hi+P.y*hj⟩

theorem Primitive.db (h : Primitive a u b c j n x y z) : IsCoprime (d j (a*c)) b := by
  have hj : IsCoprime j b := by
    rw [show j= -(3*u*a^3)+b*(-x) by linear_combination -h.x_eq]
    exact h.ub.neg_left.add_mul_left_left _
  have hl : 3*d j (a*c)=j^2+b*(-u*b^2*(j+3*a*c)) := by
    have he := h.r_eq
    unfold r at he
    unfold d
    linear_combination -(j+3*a*c)*he
  have h' : IsCoprime (3*d j (a*c)) b := by
    rw [hl]
    exact hj.pow_left.add_mul_left_left _
  exact h'.of_mul_left_right

theorem Primitive.de (h : Primitive a u b c j n x y z) :
    IsCoprime (d j (a*c)) (u*d j (a*c)-c^3) := by
  obtain ⟨i,k,hi⟩ := (show IsCoprime (b^6) (d j (a*c)) from h.db.symm.pow_left)
  obtain ⟨v,w,hv⟩ := (show IsCoprime (u^2) c from h.uc.pow_left)
  have hd : IsCoprime (d j (a*c)) c := by
    exact ⟨v*(4*i+k*u^2),w-3*i*v*a^2*c,
      by linear_combination hv+v*u^2*hi+i*v*h.d_eq⟩
  rw [show u*d j (a*c)-c^3= -(c^3)+u*d j (a*c) by ring]
  exact hd.pow_right.neg_right.add_mul_right_right _

private theorem norm_add {i k l : ℤ} (hu : IsCoprime u b)
    (he : i^2-i*k+k^2=l^3) (hl : IsCoprime l b) :
    IsCoprime ((u*(k+b^3*c^3))^2-
      u*(k+b^3*c^3)*(u*(i+b^3*c^3))+(u*(i+b^3*c^3))^2) b := by
  have hc : IsCoprime (u^2*l^3) b := hu.pow_left.mul_left hl.pow_left
  have hn : (u*(k+b^3*c^3))^2-
      u*(k+b^3*c^3)*(u*(i+b^3*c^3))+(u*(i+b^3*c^3))^2 =
      u^2*l^3+b*(u^2*b^2*c^3*(i+k+b^3*c^3)) := by linear_combination u^2*he
  rw [hn]
  exact hc.add_mul_left_left _

theorem Primitive.common (h : Primitive a u b c j n x y z) :
    common (first a b c j) (second a u b c j n) b := by
  intro e
  constructor
  · rintro ⟨h1,h2⟩
    obtain ⟨i,k,hi⟩ := h.de
    obtain ⟨v,hv⟩ := h1 _ (den_clears _)
    obtain ⟨w,hw⟩ := h2 _ (den_clears _)
    change b*d j (a*c)=e*v at hv
    change b*(u*d j (a*c)-c^3)=e*w at hw
    exact ⟨i*v+k*w,by linear_combination i*hv+k*hw-b*hi⟩
  intro ha
  have he := (MixedResolventChord.intrinsic j (a*c)).2.1
  have h1 : IsCoprime ((A j (a*c))^2-A j (a*c)*B j (a*c)+(B j (a*c))^2) b := by
    rw [he]
    exact h.db.pow_left
  have h2 : IsCoprime ((u*(B j (a*c)+b^3*c^3))^2-
      u*(B j (a*c)+b^3*c^3)*(u*(A j (a*c)+b^3*c^3))+(u*(A j (a*c)+b^3*c^3))^2) b := by
    exact norm_add h.ub.of_mul_left_left.of_mul_left_right he h.db
  exact ⟨fun _ hm => dvd_trans ha (need (P:=first a b c j) (dvd_mul_right _ _) h1 hm),
    fun _ hm => dvd_trans ha (need (P:=second a u b c j n) (dvd_mul_right _ _) h2 hm)⟩

#print axioms Primitive.db
#print axioms Primitive.de
#print axioms Primitive.common

end ThreeCubesResearch.ID.Same
