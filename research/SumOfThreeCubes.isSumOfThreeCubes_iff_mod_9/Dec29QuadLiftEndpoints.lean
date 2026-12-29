import Dec29QuadLiftRound
import Dec29SpliceCombine

/-! The two endpoint classes and their common tangent constraint. -/
namespace ThreeCubesResearch.QuadLift

open Stride Splice

variable {n D E G B a b : ℤ} {A R T U : Vec}

theorem at_start (u : Weights D E G B a b) (A R : Vec) :
    Same G (D • mix a b A R) A := by
  intro i
  change D*(a*A i+b*R i) ≡ A i [ZMOD G]
  apply Int.modEq_iff_dvd.mpr
  rw [show A i-D*(a*A i+b*R i)=b*(E*A i-D*R i) by linear_combination -A i*u.eq]
  exact dvd_mul_of_dvd_left u.right _

theorem at_stop (u : Weights D E G B a b) (A R : Vec) :
    Same B (E • mix a b A R) R := by
  intro i
  change E*(a*A i+b*R i) ≡ R i [ZMOD B]
  apply Int.modEq_iff_dvd.mpr
  rw [show R i-E*(a*A i+b*R i)=a*(D*R i-E*A i) by linear_combination -R i*u.eq]
  exact dvd_mul_of_dvd_left ((dvd_pow_self B (by decide : 2≠0)).trans u.left) _

theorem on_plane (p : Chord n D E A R) (u : Weights D E G B a b) :
    polar (D • mix a b A R-A) A=0 := by
  have h : polar A A=cube A := by unfold polar cube;ring
  rw [show D • mix a b A R-A=mix D (-1) (mix a b A R) A by ext i;simp [mix];ring,
    mix_polar,mix_polar,p.tangent,h,p.start]
  linear_combination n*D^3*u.eq

theorem congr_tangent (h : Same G (D • T) A) (c : IsCoprime G D) (r : G∣polar U A) :
    G∣polar U T := by
  have e := polar_mod (A:=U) (B:=U) (fun _ => Int.ModEq.refl _) h
  rw [polar_scale] at e
  apply (c.pow_right (n:=2)).dvd_of_dvd_mul_left
  have d := dvd_sub r e.dvd
  rwa [sub_sub_cancel] at d

#print axioms at_start
#print axioms at_stop
#print axioms on_plane
#print axioms congr_tangent

end ThreeCubesResearch.QuadLift
