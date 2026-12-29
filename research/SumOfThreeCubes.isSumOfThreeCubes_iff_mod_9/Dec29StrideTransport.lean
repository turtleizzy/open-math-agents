import Dec29StridePlane
import Dec29StrideCubic
import Dec29StrideQuadratic

/-! Finite transfer of tangency across a long stretch of collinear increments. -/
namespace ThreeCubesResearch.Stride

variable {H r m : ℕ} {u a b : Vec} {n A t : ℤ}

theorem transfer (tiny : 1000*(4*H+112) ≤ r) (late : 4096*r ≤ m)
    (hu : Width H u) (ha : Width H a) (hb : Width H b) (hn : Bits H n)
    (arg : Bits (64*r) A)
    (ne : cube (u+A • a+t • b)-n≠0)
    (p : Deep m (cube (u+A • a+t • b)-n))
    (q : Deep m (polar b (u+A • a+t • b)))
    (start : Deep r (3*polar a (u+A • a+t • b))) :
    Deep (m/5) (3*polar a (u+A • a+t • b)) := by
  rw [in_plane] at p ne
  rw [along] at q
  rw [across u a b n] at start ⊢
  have sg := first_grain hu ha hb
  have sh := second_grain hu ha hb
  have sc := base_grain hu ha hn
  have bound : 1000*(4*H+12+100) ≤ r := by omega
  by_cases h : cube b=0
  · simp only [h,zero_mul,zero_add] at ne p q
    exact (quadratic bound late arg sg sh sc p q start).resolve_left ne
  · exact cubic bound late arg (hb.cube.mono (by omega)) h sg sh sc p q start

#print axioms transfer

end ThreeCubesResearch.Stride
