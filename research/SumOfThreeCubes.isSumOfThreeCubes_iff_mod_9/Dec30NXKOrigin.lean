import Dec30NXKSelect

/-! A polynomial section on the twisted Klein cubic either has a common factor at specialization or has a nonzero value modulo three at the origin. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace Klein

def Section (a b c : ℤ[X]) := X^3*a*b^2+b*c^2+c*a^2=3*X

def Rows (a b c : ℤ[X]) (w : ℤ) :=
  Toric.Row (3*w) (w^3*a.eval w*b.eval w^2) (b.eval w*c.eval w^2)
    (c.eval w*a.eval w^2) (w*a.eval w*b.eval w*c.eval w)

variable {a b c : ℤ[X]}

theorem Section.row (s : Section a b c) (w : ℤ) : Rows a b c w := by
  unfold Section at s
  constructor
  · simpa using congrArg (fun p : ℤ[X] => p.eval w) s
  ring

theorem Section.transform (s : Section a b c) :
    phi (X*a) (X^2*b) c=3*X^3 := by
  unfold phi
  unfold Section at s
  linear_combination X^2*s

theorem Section.origin (s : Section a b c) (h : c.eval 0≠0) :
    (red c).eval 0≠0 := by
  have l : b.eval 0*c.eval 0+a.eval 0^2=0 := by
    apply mul_left_cancel₀ h
    have e := (s.row 0)
    unfold Rows at e
    linear_combination e.level
  unfold Section at s
  have j := congrArg (fun p : ℤ[X] => (derivative p).eval 0) s
  simp [derivative_mul,derivative_pow] at j
  intro e
  rw [show (0:F)=((0:ℤ):F) by simp,eval_red,Int.cast_zero,ZMod.intCast_zmod_eq_zero_iff_dvd] at e
  obtain ⟨q,hq⟩ := e
  norm_num at hq
  have r : (3:ℤ) ∣ a.eval 0^2 := ⟨-b.eval 0*q,by linear_combination l-b.eval 0*hq⟩
  obtain ⟨p,hp⟩ := (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow r
  have t : (9:ℤ) ∣ 3 := by
    refine ⟨(derivative b).eval 0*q^2 - (derivative c).eval 0*p^2+
      2*q*p*(derivative a).eval 0,?_⟩
    rw [hq,hp] at l j
    linear_combination -j+2*(derivative c).eval 0*l
  exact (by decide : ¬(9:ℤ) ∣ 3) t

#print axioms Section.row
#print axioms Section.transform
#print axioms Section.origin
end Klein

end ThreeCubesResearch.NX
