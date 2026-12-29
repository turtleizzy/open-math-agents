import Dec29StrideRoot
import Dec29StrideEliminate

/-! Exact criticality of the discriminant propagates dyadic precision past a long gap. -/
namespace ThreeCubesResearch.Stride

open Polynomial

noncomputable def discr (B D : ℤ[X]) := D^2-C 4*B^3

theorem discr_slope (B D : ℤ[X]) (a : ℤ) :
    (derivative (discr B D)).eval a =
      2*D.eval a*(derivative D).eval a-12*(B.eval a)^2*(derivative B).eval a := by
  simp [discr,derivative_pow]
  ring

variable {m r H : ℕ} {A u z : ℤ} {B D : ℤ[X]}

theorem propagate (tiny : 100*(H+100) ≤ r) (late : 4096*r ≤ m)
    (arg : Bits (64*r) A) (sb : Grain H 6 B) (sd : Grain H 9 D)
    (b : Deep m (B.eval A-u^2)) (c : Deep m (D.eval A-2*u^3))
    (p : Deep m ((derivative D).eval A-3*u*(derivative B).eval A-z))
    (start : Deep r z) : Deep (m/4) z := by
  have four : Grain 2 0 (C 4) := Grain.const (by norm_num [Bits])
  have bound : Grain (3*H+6) 18 (discr B D) :=
    (sd.sq.sub (four.mul sb.cube)).mono (by omega) (by decide)
  have hit : (discr B D).eval A=0 := by
    apply (bound.size arg).1.zero (m:=m) _ (by omega)
    simpa [discr] using b.delta c
  have dp : Deep m ((derivative (discr B D)).eval A-2*D.eval A*z) := by
    rw [discr_slope]
    exact b.slope c p
  have slope := bound.critical hit (r:=r) (by omega)
    ((dp.down (by omega)).move (start.mul_left _))
  by_cases h : D.eval A=0
  · rw [h] at c
    have y := c.third (k:=m/4) (by omega)
    have sm : Deep (m/4) ((derivative D).eval A-z) := by
      rw [show (derivative D).eval A-z =
        ((derivative D).eval A-3*u*(derivative B).eval A-z)+3*u*(derivative B).eval A by ring]
      exact (p.down (by omega)).add ((y.mul_left _).mul_right _)
    have e := (sd.mono le_rfl (by decide : 9 ≤ 18)).critical h (r:=r)
      (by omega) ((sm.down (by omega)).move start)
    exact sm.move' (by simp [e,Deep])
  have dy := dp.move' (by simp [slope,Deep])
  exact dy.cancel ((show Bits 1 2 by norm_num [Bits]).mul (sd.size arg).1)
    (mul_ne_zero (by decide) h) (by omega)

#print axioms discr_slope
#print axioms propagate

end ThreeCubesResearch.Stride
