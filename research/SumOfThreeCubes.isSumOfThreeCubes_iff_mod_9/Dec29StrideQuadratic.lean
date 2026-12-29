import Dec29StridePropagation

/-! Degree drops during transport, including a line on which the cubic is constant. -/
namespace ThreeCubesResearch.Stride

open Polynomial

variable {m r H : ℕ} {A x f : ℤ} {g h c : ℤ[X]}

noncomputable def dropPoly (g h c : ℤ[X]) := C 4*g*c-C 3*h^2

theorem quadratic (tiny : 1000*(H+100) ≤ r) (late : 4096*r ≤ m)
    (arg : Bits (64*r) A)
    (sg : Grain H 3 g) (sh : Grain H 3 h) (sc : Grain H 3 c)
    (p : Deep m (3*g.eval A*x^2+3*h.eval A*x+c.eval A))
    (q : Deep m (2*g.eval A*x+h.eval A))
    (start : Deep r (3*(derivative g).eval A*x^2+3*(derivative h).eval A*x+
                      (derivative c).eval A)) :
    3*g.eval A*x^2+3*h.eval A*x+c.eval A=0 ∨
    Deep (m/5) (3*(derivative g).eval A*x^2+3*(derivative h).eval A*x+
                      (derivative c).eval A) := by
  by_cases nz : g.eval A=0
  · left
    rw [nz, mul_zero,zero_mul,zero_add] at q
    have z := (sh.size arg).1.zero q (by omega)
    rw [nz,z] at p ⊢
    simp only [mul_zero,zero_mul,zero_add] at p ⊢
    exact (sc.size arg).1.zero p (by omega)
  right
  have three : Grain 2 0 (C 3) := Grain.const (by norm_num [Bits])
  have four : Grain 2 0 (C 4) := Grain.const (by norm_num [Bits])
  have sd : Grain (2*H+6) 18 (dropPoly g h c) :=
    (((four.mul sg).mul sc).sub (three.mul sh.sq)).mono (by omega) (by decide)
  have d : Deep m ((dropPoly g h c).eval A) := by
    rw [show (dropPoly g h c).eval A =
      4*g.eval A*(3*g.eval A*x^2+3*h.eval A*x+c.eval A)-
      3*(2*g.eval A*x+h.eval A)*(2*g.eval A*x+h.eval A) by simp [dropPoly];ring]
    exact (p.mul_left _).sub (q.mul_left _)
  let z := 3*(derivative g).eval A*x^2+3*(derivative h).eval A*x+(derivative c).eval A
  have e : Deep m ((derivative (dropPoly g h c)).eval A-4*g.eval A*z) := by
    rw [show (derivative (dropPoly g h c)).eval A-4*g.eval A*z =
      4*(derivative g).eval A*(3*g.eval A*x^2+3*h.eval A*x+c.eval A)-
        6*(2*(derivative g).eval A*x+(derivative h).eval A)*(2*g.eval A*x+h.eval A) by
      simp [dropPoly,derivative_pow,z]
      ring]
    exact (p.mul_left _).sub (q.mul_left _)
  have hit := (sd.size arg).1.zero d (by omega)
  have s := sd.critical hit (r:=r) (by omega)
    ((e.down (by omega)).move (start.mul_left _))
  exact (e.move' (by simp [s,Deep])).cancel ((show Bits 2 4 by norm_num [Bits]).mul (sg.size arg).1)
    (mul_ne_zero (by decide) nz) (by omega)

#print axioms quadratic

end ThreeCubesResearch.Stride
