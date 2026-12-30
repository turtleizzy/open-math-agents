import Dec30SecElim

/-! An explicit inverse at a specified input third coordinate. -/
namespace ThreeCubesResearch.SecantMap

open GURotateSecant
set_option maxHeartbeats 900000

def Param (n m b g s l : ℚ) : Prop :=
  ∃ h : ℚ, m=V n g h ∧ b=B g h ∧ W n g h*s=3*g*n*(n+m) ∧
    3*m*l=Q n g h*s+P n g h

theorem param_iff {n m b g s l : ℚ} : Param n m b g s l ↔
    eqG n m b g=0 ∧ eqS n m b g s=0 ∧ eqL n m b g s l=0 := by
  constructor
  · rintro ⟨h,rfl,rfl,hw,hp⟩
    obtain ⟨a,b,c⟩ := original n g h s l
    exact ⟨a,b.trans (sub_eq_zero.mpr hw),c.trans (sub_eq_zero.mpr hp.symm)⟩
  rintro ⟨hg,hs,hl⟩
  let h := b-g^2
  have hb : b=B g h := by unfold B h;ring
  have hm : m=V n g h := by
    unfold V h
    unfold eqG at hg
    linear_combination hg
  refine ⟨h,hm,hb,?_,?_⟩
  · rw [hm,hb] at hs
    rw [hm]
    exact sub_eq_zero.mp ((original n g h s l).2.1.symm.trans hs)
  · rw [hm,hb] at hl
    rw [hm]
    exact (sub_eq_zero.mp ((original n g h s l).2.2.symm.trans hl)).symm

theorem invert {n m b g s l : ℚ} (hp : Param n m b g s l) :
    elim n m b s l=0 ∧ num n m b s l=2*coeff n m b s*g := by
  obtain ⟨hg,hs,hl⟩ := param_iff.mp hp
  constructor
  · rw [eliminate n m b g s l,hg,hs,hl];ring
  · exact sub_eq_zero.mp (by rw [linear,hs,hl];ring)

def inverse (n m b s l : ℚ) := num n m b s l/(2*coeff n m b s)

theorem recover {n m b s l : ℚ} (hb : b≠0) (hs : s≠0) (hc : coeff n m b s≠0)
    (ht : surface n m b s l=0) (hd : elim n m b s l=0) :
    Param n m b (inverse n m b s l) s l := by
  let g := inverse n m b s l
  have e : num n m b s l-2*coeff n m b s*g=0 := by
    unfold g inverse
    field_simp
    ring
  have hl : eqL n m b g s l=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (by norm_num : (2:ℚ)≠0)
      (pow_ne_zero 2 hc))
    rw [back,e,hd,ht]
    ring
  have hw : eqS n m b g s=0 := by
    rw [linear,hl] at e
    linarith
  have hg : eqG n m b g=0 := by
    rw [eliminate n m b g s l,hl,hw] at hd
    apply (mul_eq_zero.mp ?_).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℚ)≠0) (pow_ne_zero 3 hb)) hs)
    linear_combination -hd
  exact param_iff.mpr ⟨hg,hw,hl⟩

theorem unique {n m b s l g : ℚ} (hc : coeff n m b s≠0) (hp : Param n m b g s l) :
    g=inverse n m b s l := by
  rw [inverse,(invert hp).2]
  field_simp

#print axioms recover
#print axioms unique

end ThreeCubesResearch.SecantMap
