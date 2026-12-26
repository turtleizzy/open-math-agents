import Dec26SexticWide
import Dec26SexticOneTest
import Dec26SexticIntegral
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! The exact integer test in the open binary cubic coordinates,
normalized to a unit value. It includes a rational condition on the
output point, which need not hold for every representation. -/

namespace ThreeCubesResearch.SexticCubic

open SumOfThreeCubes

def Test (n s : ℤ) : Prop :=
  ∃ A B d p q : ℚ, s≠0 ∧ d≠0 ∧ L n A B=s*d^2 ∧ M n A B=(s*d)^3 ∧
    F n A B p q=1 ∧ ∃ v : ℤ, j n A B s d p q=9*(2*(v:ℚ)-s)

variable {n s : ℤ}

theorem of_test (t : Test n s) : IsSumOfThreeCubes n := by
  obtain ⟨A,B,d,p,q,hs,hd,hl,hm,hf,v,hv⟩ := t
  obtain ⟨x,y,z,_,e⟩ := one_test (s:=s) (n:=n) (u:=1) (r:=2*v-s)
    hl hm (by simpa using hf) hs hd (by decide) (by simpa using hv) (by omega)
  exact ⟨x,y,z,e.symm⟩

theorem exceptional (h : 2*s^3+9*n=0) : IsSumOfThreeCubes n := by
  have d : 3∣s^3 := ⟨s^3+3*n,by linear_combination -h⟩
  obtain ⟨a,ha⟩ := Int.prime_three.dvd_of_dvd_pow d
  rw [ha] at h
  refine ⟨a,a,-2*a,?_⟩
  apply mul_left_cancel₀ (by decide : (9:ℤ)≠0)
  linear_combination h

theorem test_iff (hn : n≠0) (hs : s≠0) (hne : 2*s^3+9*n≠0) :
    Test n s ↔ ∃ x y z : ℤ, x+y= -s ∧ x^3+y^3+z^3=n ∧ Aux n s z (x-y) := by
  constructor
  · rintro ⟨A,B,d,p,q,_,hd,hl,hm,hf,v,hv⟩
    let r := 2*v-s
    have hj : j n A B s d p q=9*(r:ℚ) := by simpa [r] using hv
    let Z := h n A B s d p q/3
    have ct : Chart n s Z r :=
      ⟨A,B,d,p,q,1,by exact_mod_cast hs,hd,by decide,hl,hm,by simpa using hf,
        by unfold Z; ring,by simpa using hj⟩
    have big : 4*Z^3=((s^3+4*n+3*s*r^2:ℤ):ℚ) := by
      push_cast
      linear_combination chart_level ct
    obtain ⟨z,hz⟩ := GUCovariant.quarter_cube big
    rw [hz] at big ct
    have small : 4*z^3=s^3+4*n+3*s*r^2 := by exact_mod_cast big
    refine ⟨v-s,-v,z,by ring,?_,?_⟩
    · unfold r at small
      apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
      linear_combination small
    · rw [show ((v-s:ℤ):ℚ)-((-v:ℤ):ℚ)=(r:ℚ) by unfold r; push_cast; ring]
      exact chart_aux ct
  · rintro ⟨x,y,z,hxy,hxyz,ha⟩
    have ev : 4*z^3-3*s*(x-y)^2=s^3+4*n := by
      rw [show s= -(x+y) by omega]
      linear_combination 4*hxyz
    have ct : Chart n s z (x-y) :=
      (chart_iff (by exact_mod_cast hn) (by exact_mod_cast hs) (by exact_mod_cast hne)).mpr
        ⟨by exact_mod_cast ev,ha⟩
    obtain ⟨A,B,d,p,q,u,_,hd,hu,hl,hm,hf,_,hj⟩ := ct
    refine ⟨A,B,d,p/u,q/u,hs,hd,hl,hm,?_, -y,?_⟩
    · unfold F at hf ⊢
      field_simp
      linear_combination hf
    · have hr : (x:ℚ)-y=2*((-y:ℤ):ℚ)-s := by exact_mod_cast (by omega : x-y=2*(-y)-s)
      rw [←hr]
      unfold j C E at hj ⊢
      field_simp
      linear_combination hj

theorem auxiliary_on_progression {x y z m : ℤ} {u d h w : ℚ}
    (pt : SexticPair.Point n x y z m u d h w) : Aux n (-m) z (x-y) := by
  exact approximate_aux pt.nz pt.np (SexticPair.fixed pt.nz n d h)
    (by rw [pt.mult];ring) pt.third.symm pt.diff.symm

#print axioms of_test
#print axioms exceptional
#print axioms test_iff
#print axioms auxiliary_on_progression

end ThreeCubesResearch.SexticCubic
