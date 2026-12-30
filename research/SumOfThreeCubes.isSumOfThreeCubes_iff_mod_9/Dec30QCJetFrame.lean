import Dec30QCJetDescent
import Dec30QCJetResidue
import Mathlib.RingTheory.Nilpotent.Basic

/-! Lifting the residue test to the finite ring and descending the full degree. -/
namespace ThreeCubesResearch.QC

namespace Jet

open Polynomial

variable {R K : Type*} [CommRing R] [Field K]

structure Reduction (f : R →+* K) : Prop where
  onto : Function.Surjective f
  kernel : ∃ p : R, IsNilpotent p ∧ ∀ a : R, f a=0 → p ∣ a

namespace Reduction

variable {f : R →+* K} {A B : R[X]}

theorem nil (hf : Reduction f) (h : A.map f=0) : IsNilpotent A := by
  obtain ⟨p,⟨m,hm⟩,hk⟩ := hf.kernel
  have hd : C p ∣ A := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply hk
    rw [← coeff_map,h,coeff_zero]
  obtain ⟨D,rfl⟩ := hd
  exact ⟨m,by rw [mul_pow,← map_pow,hm,map_zero,zero_mul]⟩

theorem lift (hf : Reduction f) (h : IsCoprime (A.map f) (B.map f)) :
    IsCoprime A B := by
  obtain ⟨u,v,hu⟩ := h
  obtain ⟨U,rfl⟩ := map_surjective f hf.onto u
  obtain ⟨V,rfl⟩ := map_surjective f hf.onto v
  have he : IsNilpotent (U*A+V*B-1) := by
    apply hf.nil
    rw [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_mul,Polynomial.map_one,hu,sub_self]
  have h₀ := he.isUnit_add_one
  rw [sub_add_cancel] at h₀
  obtain ⟨w,hw⟩ := h₀.exists_left_inv
  exact ⟨w*U,w*V,by linear_combination hw⟩

end Reduction

variable [CharP R 9] [CharP K 3]

theorem reduced_face {f : R →+* K} (hf : Reduction f) (hk : CubeKernel R)
    {x y z : R[X]} {n h : R} (hn : x^3+y^3+z^3=C n)
    (hs : 3*(C h)^3=0) (hh : C h ∣ x+y+z)
    (hx : IsUnit (x+z).leadingCoeff) (hy : IsUnit (y+z).leadingCoeff)
    {A B G H : K[X]} {b j : ℕ} {c : K} (hpos : b ≠ 0)
    (ha : (x+z).map f=expand K b A)
    (hb : (y+z).map f=expand K b B)
    (hg : (x+y).map f=expand K b G)
    (hc : c ≠ 0) (hj : ¬3 ∣ j)
    (he : A*B*G=X^j*H^3-C c) :
    (x+z).natDegree=0 ∧ (y+z).natDegree=0 := by
  obtain ⟨hab,hag,hbg⟩ := coprime_frame hc hj he
  have hab' := hf.lift (show IsCoprime ((x+z).map f) ((y+z).map f) by
    rw [ha,hb];exact (isCoprime_expand hpos).mpr hab)
  have hag' := hf.lift (show IsCoprime ((x+z).map f) ((x+y).map f) by
    rw [ha,hg];exact (isCoprime_expand hpos).mpr hag)
  have hbg' := hf.lift (show IsCoprime ((y+z).map f) ((x+y).map f) by
    rw [hb,hg];exact (isCoprime_expand hpos).mpr hbg)
  obtain ⟨h₁,h₂,_⟩ := full_face hk hn hs hh hx hy hab' hag' hbg'
  exact ⟨h₁,h₂⟩

#print axioms Reduction.nil
#print axioms Reduction.lift
#print axioms reduced_face

end Jet

end ThreeCubesResearch.QC
