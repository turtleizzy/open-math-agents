import EisensteinResidual
import Mathlib.RingTheory.Int.Basic

/-! For a nonzero signed residual R there is a unique signed integer
m with R/m an Eisenstein norm and m having no nonunit norm divisor.
Every other possible multiplier is m times an integer norm. -/
namespace ThreeCubesResearch.NormDivision
open EisensteinResidual QuadraticAlgebra

def Reduced (m : ℤ) : Prop := ∀ d : Eis, d.norm ∣ m → d.norm=1

def Core (R m : ℤ) : Prop := Reduced m ∧ ∃ A : Eis, R=m*A.norm

theorem reduce {R : ℤ} (hr : R≠0) : ∃ m : ℤ, Core R m := by
  classical
  let P := fun t : ℕ => ∃ (m : ℤ) (A : Eis), R=m*A.norm ∧ m.natAbs=t
  have ex : ∃ t, P t := ⟨R.natAbs,R,1,by simp,rfl⟩
  obtain ⟨m,A,h,eq⟩ := Nat.find_spec ex
  have hm : m≠0 := fun e => hr (by simp [h,e])
  refine ⟨m,?_,A,h⟩
  rintro d ⟨k,hk⟩
  have hd : d≠0 := fun e => hm (by simp [hk,e])
  have kn : k≠0 := fun e => hm (by simp [hk,e])
  have ne : R=k*(d*A).norm := by rw [h,hk,map_mul];ring
  have le := Nat.find_min' ex (show P k.natAbs from ⟨k,d*A,ne,rfl⟩)
  rw [←eq,hk,Int.natAbs_mul] at le
  have dp := norm_pos hd
  have lp : d.norm.natAbs≤1 := by
    apply le_of_mul_le_mul_right _ (Int.natAbs_pos.mpr kn)
    simpa using le
  omega

private theorem cut {s m : ℤ} {C A : Eis} (hn : C≠0)
    (e : s*C.norm=m*A.norm) :
    ∃ c a : Eis, c≠0 ∧ c∣C ∧ a∣A ∧ IsCoprime c a ∧ s*c.norm=m*a.norm := by
  obtain ⟨c,ec⟩ := IsBezout.gcd_dvd_left C A
  obtain ⟨a,ea⟩ := IsBezout.gcd_dvd_right C A
  obtain ⟨x,y,eg⟩ := IsBezout.gcd_eq_sum C A
  have g0 : IsBezout.gcd C A ≠ 0 := fun h => hn (by rw [ec,h,zero_mul])
  have c0 : c≠0 := fun h => hn (by rw [ec,h,mul_zero])
  refine ⟨c,a,c0,⟨_,ec.trans (mul_comm _ _)⟩,⟨_,ea.trans (mul_comm _ _)⟩,⟨x,y,?_⟩,?_⟩
  · apply mul_left_cancel₀ g0
    linear_combination eg - x*ec - y*ea
  · conv_lhs at e => rw [ec,map_mul]
    conv_rhs at e => rw [ea,map_mul]
    apply mul_left_cancel₀ (norm_pos g0).ne'
    linear_combination e

private theorem descend_dvd {a b : ℤ}
    (h : algebraMap ℤ Eis a ∣ algebraMap ℤ Eis b) : a∣b := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t.re,by simpa [re_mul] using congrArg QuadraticAlgebra.re ht⟩

private theorem norm_coprime {c a : Eis}
    (h : IsCoprime c a) (k : IsCoprime c (star a)) :
    IsCoprime (algebraMap ℤ Eis c.norm) (algebraMap ℤ Eis a.norm) := by
  rw [algebraMap_norm_eq_mul_star,algebraMap_norm_eq_mul_star]
  have q : IsCoprime (star c) a := by
    simpa only [starRingEnd_apply,star_star] using k.map (starRingEnd Eis)
  have r : IsCoprime (star c) (star a) := h.map (starRingEnd Eis)
  exact (h.mul_right k).mul_left (q.mul_right r)

/-- Cancel common factors twice, first with A and then with its conjugate.
The norms are coprime after the second cancellation. -/
theorem multiple {s m : ℤ} {C A : Eis} (hm : Reduced m) (hn : C≠0)
    (e : s*C.norm=m*A.norm) : ∃ L : Eis, s=m*L.norm := by
  obtain ⟨c,a,hc,_,_,cop,h⟩ := cut hn e
  obtain ⟨d,b,_,dc,ba,db,r⟩ := cut (A:=star a) hc (by rw [norm_star];exact h)
  have db' : IsCoprime d (star b) := by
    obtain ⟨t,ht⟩ := ba
    have bs : star b ∣ a := ⟨star t,by simpa [mul_comm] using congrArg star ht⟩
    exact (cop.of_isCoprime_of_dvd_left dc).of_isCoprime_of_dvd_right bs
  have dvd : d.norm ∣ m := by
    have eq := congrArg (algebraMap ℤ Eis) r
    rw [map_mul,map_mul] at eq
    apply descend_dvd
    apply (norm_coprime db db').dvd_of_dvd_mul_right
    rw [←eq]
    exact dvd_mul_left _ _
  rw [hm d dvd,mul_one] at r
  exact ⟨b,r⟩

theorem Core.factor {R m s : ℤ} {C : Eis} (h : Core R m) (hr : R≠0)
    (e : R=s*C.norm) : ∃ L : Eis, s=m*L.norm := by
  obtain ⟨hm,A,ha⟩ := h
  have hc : C≠0 := fun e0 => hr (by simp [e,e0])
  exact multiple hm hc (e.symm.trans ha)

theorem Core.unique {R m s : ℤ} (h : Core R m) (k : Core R s) (hr : R≠0) :
    s=m := by
  obtain ⟨C,e⟩ := k.2
  obtain ⟨L,eq⟩ := h.factor hr e
  have hL := k.1 L ⟨m,eq.trans (mul_comm _ _)⟩
  rw [eq,hL,mul_one]

theorem canonical {R : ℤ} (hr : R≠0) : ∃! m : ℤ, Core R m := by
  obtain ⟨m,h⟩ := reduce hr
  exact ⟨m,h,fun _ k => h.unique k hr⟩

theorem Reduced.square {m d : ℤ} (h : Reduced m) (hd : d^2∣m) : d^2=1 := by
  simpa using h (d:Eis) (by simpa using hd)

theorem Reduced.three {m : ℤ} (h : Reduced m) : ¬3∣m := by
  let d : Eis := ⟨1,-1⟩
  have de : d.norm=3 := by rw [norm_formula];norm_num [d]
  intro hd
  have := h d (by rw [de];exact hd)
  omega

#print axioms canonical
#print axioms Core.factor
#print axioms Reduced.square
#print axioms Reduced.three

end ThreeCubesResearch.NormDivision
