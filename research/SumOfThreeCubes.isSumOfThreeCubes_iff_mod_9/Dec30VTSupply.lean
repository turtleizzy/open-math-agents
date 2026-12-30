import Dec30VTDirection

/-! A conditional progression supplying primitive quartic rows in every signed admissible class. -/
namespace ThreeCubesResearch.VT

open NX.Toric

set_option maxHeartbeats 1800000

namespace Ordinary

theorem sign_mul {x n T : ℤ} (v : 9∣x-1 ∨ 9∣x+1) (i : 9∣n-T ∨ 9∣n+T) :
    9 ∣ n*x-T ∨ 9 ∣ n*x+T := by
  rcases v with h|h
  · have := dvd_mul_of_dvd_right h n
    rw [mul_sub,mul_one] at this
    omega
  have := dvd_mul_of_dvd_right h n
  rw [mul_add,mul_one] at this
  omega

theorem times {x y n : ℤ} (h : 243*n∣y-x) : 9∣n*y-n*x := by
  obtain ⟨i,h⟩ := h
  exact ⟨27*n^2*i,by linear_combination n*h⟩

theorem path {n r : ℤ} (hn : n≠0) (hr : r≠0) (s : 3∣r)
    (d : n%9=0 ∨ n%9=1 ∨ n%9=2 ∨ n%9=7 ∨ n%9=8) (q : (chart hn hr).Usable) :
    Nonempty (chart hn hr).Path := by
  obtain ⟨e,pos,inc,y⟩ := q
  have div := thick hn hr s
  have nz : 243*n≠0 := mul_ne_zero (by decide) hn
  have ym : IsCoprime (243*n) e.y := by
    rw [show (243:ℤ)=3^5 by decide]
    exact y.of_mul_left_left.pow_left.mul_left y.of_mul_left_right
  by_cases w : 9∣n
  · exact Chart.progression pos inc div nz ym isCoprime_one_right
      fun _ _ z => zero_case hn hr s z w
  have v : ¬3∣n := by omega
  have ds : 9∣(chart hn hr).disc := dvd_trans (show 9∣243*n from ⟨27*n,by ring⟩) div
  have sign := Chart.sign (p:=chart hn hr) e ds
  have vt : 243∣243*n := dvd_mul_right _ _
  by_cases i : 9∣n-1 ∨ 9∣n+1
  · refine Chart.progression27 pos inc div nz ym ?_
    intro u x z
    refine regular hn hr (T:=3) s (e:=u) (by norm_num;exact z) (Ramified.tri v)
      (triple_case hn hr s z) ?_ v (by have := vt.trans z;omega)
    have := sign_mul sign i
    have := times x
    norm_num
    omega
  have j := sign_mul (T:=2) sign (by omega : 9∣n-2 ∨ 9∣n+2)
  rcases j with j|j
  · refine Chart.progression pos inc div nz ym isCoprime_one_right ?_
    intro k x z
    let u := e^(2*k+1)
    change 243*n ∣ u.y-1 at z
    change 243*n ∣ u.x-e.x at x
    refine regular hn hr (T:=1) s (e:=u) (by simpa using z) isCoprime_one_left
      (three (reduce_residues hn hr (x:=u.x) s z).2.2.1) ?_ v (by have := vt.trans z;omega)
    have := times x
    norm_num
    omega
  refine Chart.progression pos inc div nz ym isCoprime_one_right.neg_right ?_
  intro k x z
  let u := e^(2*k+1)
  change 243*n ∣ u.y-(-1) at z
  change 243*n ∣ u.x-e.x at x
  refine regular hn hr (T:= -1) s (e:=u) (by norm_num at z ⊢;exact z)
    isCoprime_one_left.neg_left ?_ ?_ v (by have := vt.trans z;omega)
  · apply lift_sign
    right
    simpa using (reduce_residues hn hr (x:=u.x) s z).2.2.1
  have := times x
  norm_num
  omega

#print axioms path

end Ordinary

end ThreeCubesResearch.VT
