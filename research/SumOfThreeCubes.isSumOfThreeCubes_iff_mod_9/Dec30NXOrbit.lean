import Dec30NXOrb

/-! Unbounded common denominators with prescribed congruence and paired roots. -/

namespace ThreeCubesResearch.NX
open MarkedShift Dec27GE GUCone.Approx

set_option maxHeartbeats 2000000

namespace SplitShift
variable {n g B m : ℤ}

private theorem denominator_core (hg : 0 < g) (dm : m ≠ 0) (n Z : ℤ) :
    ∃ B s : ℤ, Z < B ∧ B ≡ 1 [ZMOD m] ∧ B ∣ norm n g s := by
  have hz := abs_nonneg Z
  have hz' := le_abs_self Z
  have hn₁ := le_abs_self n
  have hn₂ := neg_le_abs n
  let C := n^2+g^3
  have pc : 0 < C := by unfold C; positivity
  let d := m^2*(|Z|+2*|n|+2)
  have hd : |Z|+2*|n|+2 ≤ d := by
    have : (1:ℤ) ≤ m^2 := by have := sq_pos_of_ne_zero dm; omega
    exact le_mul_of_one_le_left (by positivity) this
  let s := d*C
  have hs : d ≤ s := le_mul_of_one_le_right (by omega) (by omega)
  have h3 : 2*|n| < s^3 := by
    have : s ≤ s^3 := by
      rw [show s^3=s*s^2 by ring]
      exact le_mul_of_one_le_right (by omega) (by
        have := sq_pos_of_ne_zero (show s ≠ 0 by omega)
        omega)
    omega
  let Q := s^2*(s^3-2*n)+3*g*(s^3+2*n)+3*s*g^2
  have hq : 0 < Q := by
    have hp : 0 < s^3-2*n := by omega
    have hn : 0 < s^3+2*n := by omega
    have ps : 0 < s := by omega
    unfold Q
    positivity
  have hdq : d ≤ d*Q := le_mul_of_one_le_right (by omega) (by omega)
  refine ⟨1+d*Q,s,by omega,Int.modEq_iff_dvd.mpr
    ⟨-m*(|Z|+2*|n|+2)*Q,by unfold d; ring⟩,C,?_⟩
  unfold Q s C norm rel co
  ring

structure Paired (n g m B i u : ℤ) : Prop where
  one : B ≡ 1 [ZMOD m]
  two : IsCoprime B 2
  coeff : IsCoprime B g
  level : IsCoprime B n
  square : i^2 ≡ -g [ZMOD B^2]
  cube : u^3 ≡ n [ZMOD B]

theorem denominators (hn : n ≠ 0) (hg : 0 < g) (hd : disc n g ≠ 0)
    (hm : m ≠ 0) (Z : ℤ) :
    ∃ B i u : ℤ, Z < B ∧ Paired n g m B i u := by
  have w : 2*g*n*disc n g*m ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hg.ne') hn) hd) hm
  obtain ⟨B,s,hb,hc,hs⟩ := denominator_core hg w n Z
  have e : IsCoprime B (2*g*n*disc n g*m) := (coprime_mod hc isCoprime_one_right).symm
  have j := e.of_mul_right_left
  have k := j.of_mul_right_left
  have a := k.of_mul_right_left
  obtain ⟨i,u,hi,hu⟩ := paired_roots hs j.of_mul_right_right a.of_mul_right_right
    a.of_mul_right_left
  exact ⟨B,i,u,hb,hc.of_dvd (dvd_mul_left _ _),a.of_mul_right_left,
    a.of_mul_right_right,k.of_mul_right_right,hi,hu⟩

#print axioms denominators
end SplitShift

end ThreeCubesResearch.NX
