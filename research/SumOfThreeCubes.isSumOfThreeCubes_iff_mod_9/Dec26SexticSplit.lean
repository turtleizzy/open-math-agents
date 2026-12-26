import Dec26SexticTest
import Dec26GUSplitNine

/-! The new condition contains the nonsingular split construction.
There are whole integer levels it reaches that the split test misses. -/

namespace ThreeCubesResearch.SexticCubic

theorem split_aux {n s r z B t : ℚ} (hb : B≠0)
    (hz : z=B+3*s*t^2) (hr : r= -t*(B+2*z))
    (he : 4*z^3-3*s*r^2=s^3+4*n) : Aux n s z r := by
  let V := s*(3*B*t+s)/(2*B)
  refine ⟨-B-t*V,V,?_⟩
  rw [hr,hz] at he ⊢
  have hv : 2*B*V=s*(3*B*t+s) := by unfold V; field_simp
  linear_combination -3*s/4*he + (3*B*V/2 + 3*s*(s-3*B*t)/4)*hv

theorem line (x b : ℚ) : Aux (x^3-9*b^3) (b-x) (-2*b) (x+b) := by
  exact ⟨-x,3*b,by ring⟩

theorem beyond_split (a b : ℤ) :
    let x := 3*a
    let w := 1+3*b
    let n := x^3-9*w^3
    Test n (w-x) ∧ ¬GUSplit.Source n := by
  let x := 3*a
  let w := 1+3*b
  let n := x^3-9*w^3
  change Test n (w-x) ∧ ¬GUSplit.Source n
  have div : 9∣n := ⟨3*a^3-w^3,by unfold n x; ring⟩
  have bad : ¬27∣n := by
    have hn : n=27*(a^3-3*b-9*b^2-9*b^3)-9 := by unfold n x w; ring
    omega
  have ns : ¬3∣w-x := by unfold w x; omega
  have ex : 2*(w-x)^3+9*n≠0 := by
    intro eq
    apply ns
    exact Int.prime_three.dvd_of_dvd_pow
      (show 3∣(w-x)^3 from ⟨(w-x)^3+3*n,by linear_combination -eq⟩)
  refine ⟨(test_iff (by omega) (by omega) ex).mpr ?_,
    fun h => bad (GUSplit.nine_obstruction h div)⟩
  refine ⟨x,-w,-2*w,by ring,by unfold n;ring,?_⟩
  unfold n
  push_cast
  simpa only [sub_neg_eq_add] using line (x:ℚ) w

#print axioms split_aux
#print axioms beyond_split

end ThreeCubesResearch.SexticCubic
