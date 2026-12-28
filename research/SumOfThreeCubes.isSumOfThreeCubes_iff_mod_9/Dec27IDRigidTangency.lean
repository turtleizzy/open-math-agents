import Mathlib

/-! For the unbalanced case, the determinant of the two derivative vectors
in the first two coordinates must vanish. -/
namespace ThreeCubesResearch.ID.Multiplier
open Polynomial

theorem proportionalIdentity {S : Type*} [CommRing S]
    {T A B D a b h u v w : S}
    (v₁ : T*(A^2*u+B^2*v)+(1-T)*D^2*w=0)
    (v₂ : A^2*a+B^2*b+D^2*h=0) :
    T*A^2*(u*b-v*a)=D^2*(T*v*h-(1-T)*w*b) := by
  linear_combination b*v₁-T*v*v₂

theorem determinantDivisor {S : Type*} [CommRing S]
    {T A B D a b h u v w : S}
    (e : T*(A^3+B^3)+(1-T)*D^3=1)
    (v₁ : T*(A^2*u+B^2*v)+(1-T)*D^2*w=0)
    (v₂ : A^2*a+B^2*b+D^2*h=0) :
    D^2 ∣ u*b-v*a := by
  refine ⟨A*(T*v*h-(1-T)*w*b)-B*(T*u*h-(1-T)*w*a)+(1-T)*D*(u*b-v*a),?_⟩
  linear_combination (v*a-u*b)*e+(A*b-B*a)*v₁+T*(B*u-A*v)*v₂

variable {K : Type*} [Field K]

private theorem degreeEstimate {v w h b : K[X]} {k m : ℕ}
    (hv : v.natDegree≤k) (hw : w.natDegree ≤ m)
    (hh : h.natDegree ≤ m) (hb : b.natDegree≤k) :
    (X*v*h-(1-X)*w*b).natDegree ≤ 1+k+m := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans (add_le_add ?_ hh)
    refine natDegree_mul_le.trans (add_le_add ?_ hv)
    simp
  · have ho : natDegree (1-(X:K[X]))≤1 := (natDegree_sub_le _ _).trans (by simp)
    have h' := add_le_add (natDegree_mul_le.trans (add_le_add ho hw)) hb
    exact natDegree_mul_le.trans (h'.trans (by omega))

theorem tangent {A B D a b h u v w : K[X]}
    (e : X*(A^3+B^3)+(1-X)*D^3=1)
    (v₁ : X*(A^2*u+B^2*v)+(1-X)*D^2*w=0)
    (v₂ : A^2*a+B^2*b+D^2*h=0)
    (hq : D.natDegree<A.natDegree)
    (hv : v.natDegree≤A.natDegree) (hw : w.natDegree≤D.natDegree)
    (hh : h.natDegree≤D.natDegree) (hb : b.natDegree≤A.natDegree) :
    u*b-v*a=0 := by
  have hA : A≠0 := by intro H;rw [H,natDegree_zero] at hq;omega
  obtain ⟨R,hR⟩ := determinantDivisor e v₁ v₂
  have ht := proportionalIdentity v₁ v₂
  by_contra hm
  have hne : D^2*R≠0 := hR ▸ hm
  rw [hR] at ht
  have he : X*A^2*R=X*v*h-(1-X)*w*b := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul hne)
    linear_combination ht
  have dd := degreeEstimate hv hw hh hb
  rw [←he,natDegree_mul (mul_ne_zero X_ne_zero (pow_ne_zero _ hA)) (right_ne_zero_of_mul hne),
    natDegree_X_mul (pow_ne_zero _ hA),natDegree_pow] at dd
  omega

#print axioms proportionalIdentity
#print axioms determinantDivisor
#print axioms tangent
end ThreeCubesResearch.ID.Multiplier
