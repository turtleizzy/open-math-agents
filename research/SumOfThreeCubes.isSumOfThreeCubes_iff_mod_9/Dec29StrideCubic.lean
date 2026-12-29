import Dec29StridePropagation

/-! Transmission of a transverse derivative through a genuine cubic. -/
namespace ThreeCubesResearch.Stride

open Polynomial

variable {m r H : ℕ} {A x f : ℤ} {g h c : ℤ[X]}

noncomputable def bPoly (f : ℤ) (g h : ℤ[X]) := g^2-C f*h
noncomputable def dPoly (f : ℤ) (g h c : ℤ[X]) := (C f)^2*c-C 3*C f*g*h+C 2*g^3

theorem cubic (tiny : 1000*(H+100) ≤ r) (late : 4096*r ≤ m)
    (arg : Bits (64*r) A) (sf : Bits H f) (nf : f≠0)
    (sg : Grain H 3 g) (sh : Grain H 3 h) (sc : Grain H 3 c)
    (p : Deep m (f*x^3+3*g.eval A*x^2+3*h.eval A*x+c.eval A))
    (q : Deep m (f*x^2+2*g.eval A*x+h.eval A))
    (start : Deep r (3*(derivative g).eval A*x^2+3*(derivative h).eval A*x+
                      (derivative c).eval A)) :
    Deep (m/5) (3*(derivative g).eval A*x^2+3*(derivative h).eval A*x+
                      (derivative c).eval A) := by
  have fC := Grain.const sf
  have two : Grain 1 0 (C 2) := Grain.const (by norm_num [Bits])
  have three : Grain 2 0 (C 3) := Grain.const (by norm_num [Bits])
  have sb : Grain (3*H+10) 6 (bPoly f g h) :=
    (sg.sq.sub (fC.mul sh)).mono (by omega) (by decide)
  have sd : Grain (3*H+10) 9 (dPoly f g h c) :=
    (((fC.sq.mul sc).sub (((three.mul fC).mul sg).mul sh)).add
      (two.mul sg.cube)).mono (by omega) (by decide)
  obtain ⟨b,d,s⟩ := depressed (r:=(derivative g).eval A) (s:=(derivative h).eval A)
    (t:=(derivative c).eval A) p q
  have v := propagate (r:=r) (by omega) late arg sb sd
    (u:=f*x+g.eval A) (by simpa [bPoly] using b) (by simpa [dPoly] using d)
    (by
      simp only [bPoly,dPoly,derivative_sub,derivative_add,derivative_mul,derivative_C,
        derivative_pow,eval_sub,eval_add,eval_mul,eval_C,eval_zero,eval_pow]
      convert s using 1
      push_cast
      ring) (start.mul_left (f^2))
  exact v.cancel (sf.pow 2) (pow_ne_zero _ nf) (by omega)

#print axioms cubic

end ThreeCubesResearch.Stride
