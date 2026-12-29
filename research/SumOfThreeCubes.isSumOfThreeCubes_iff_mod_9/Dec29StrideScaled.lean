import Dec29StrideTransport
import Dec29StrideDet

/-! The same transition after clearing a plane minor. -/
namespace ThreeCubesResearch.Stride

variable {a b u v : Vec} {n d A t : ℤ} {r m L : ℕ}

theorem scaled (start : 1000000*L ≤ r) (big : 1000000000000 ≤ L)
    (finish : 4096*r ≤ m) (sd : Bits (2*L+1) d) (nd : d ≠ 0)
    (hu : Width (4*L) u) (ha : Width L a) (hb : Width L b) (hn : Bits L n)
    (arg : Bits (64*r) A) (eq : d • v = d • u+A • a+t • b)
    (ne : cube v-n≠0) (p : Deep m (cube v-n))
    (q : Deep m (polar b v)) (e : Deep r (polar a v)) : Deep (m/6) (polar a v) := by
  have z : Deep (m/5) (3*polar a (d • u+A • a+t • b)) := by
    refine transfer (H:=16*L) (r:=r) (n:=d^3*n) (by omega) finish
      ((hu.smul sd).mono (by omega)) (ha.mono (by omega)) (hb.mono (by omega))
      (((sd.pow 3).mul hn).mono (by omega)) arg ?_ ?_ ?_ ?_
    · rw [←eq,cube_scale,←mul_sub]
      exact mul_ne_zero (pow_ne_zero _ nd) ne
    · rw [←eq,cube_scale,←mul_sub]
      exact p.mul_left _
    · rw [←eq,polar_scale]
      exact q.mul_left _
    · rw [←eq,polar_scale]
      exact (e.mul_left _).mul_left _
  rw [←eq,polar_scale] at z
  exact z.third_unit.cancel (sd.pow 2) (pow_ne_zero 2 nd) (by omega)

#print axioms scaled

end ThreeCubesResearch.Stride
