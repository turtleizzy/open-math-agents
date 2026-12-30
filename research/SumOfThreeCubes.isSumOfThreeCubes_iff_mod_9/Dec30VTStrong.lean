import Dec30VTSwitch

/-! A switched progression in which the y-coordinate stays a unit at three. -/
namespace ThreeCubesResearch.VT

open NX.Toric

set_option maxHeartbeats 1800000

variable {n r : ℤ} {p : Chart n}

def Chart.Safe (p : Chart n) :=
  ∃ s : p.Path, ∀ j : ℕ, IsCoprime 3 (s.atIndex j).y

theorem Chart.safe_multiple (d : 3∣n) (a : Nonempty p.Path) : p.Safe := by
  obtain ⟨s⟩ := a
  exact ⟨s,fun j => (s.apply j).1.vn.of_isCoprime_of_dvd_left d⟩

theorem Chart.safe {m T : ℤ} {e : p.Unit} (pos : 0 < e.x) (inc : 0 < e.y)
    (div : m∣p.disc) (nz : m≠0) (y : IsCoprime m e.y) (t : IsCoprime m T)
    (d : 3∣m)
    (f : ∀ u : p.Unit, m∣u.x-e.x → m∣u.y-T → p.Qualifies u) : p.Safe := by
  obtain ⟨j,h⟩ := select_odd e div nz y t
  have g (i : ℕ) :
      p.Qualifies (e^(2*j+1+2*m.natAbs*i)) ∧ IsCoprime 3 (e^(2*j+1+2*m.natAbs*i)).y := by
    rw [show 2*j+1+2*m.natAbs*i=2*(j+m.natAbs*i)+1 by ring]
    refine ⟨f _ (h i).1 (h i).2,?_⟩
    obtain ⟨b,k⟩ := (h i).2
    rw [show (e^(2*(j+m.natAbs*i)+1)).y=T+m*b by linear_combination k]
    exact (t.add_mul_left_right _).of_isCoprime_of_dvd_left d
  exact ⟨⟨e,pos,inc,2*j+1,2*m.natAbs,by omega,
    by have := Int.natAbs_pos.mpr nz;omega,fun i => (g i).1⟩,fun i => (g i).2⟩

theorem Ordinary.safe (hn : n≠0) (hr : r≠0) (d : 9∣r)
    (i : n%9=0 ∨ n%9=1 ∨ n%9=2 ∨ n%9=7 ∨ n%9=8) (q : (chart hn hr).Usable) :
    (chart hn hr).Safe := by
  have s : 3∣r := by omega
  by_cases w : 9∣n
  · exact Chart.safe_multiple (by omega) (path hn hr s i q)
  obtain ⟨e,pos,inc,y⟩ := q
  have div := thick hn hr s
  have nz : 243*n≠0 := mul_ne_zero (by decide) hn
  have ym : IsCoprime (243*n) e.y := by
    rw [show (243:ℤ)=3^5 by decide]
    exact y.of_mul_left_left.pow_left.mul_left y.of_mul_left_right
  have tr : 3∣243*n := ⟨81*n,by ring⟩
  have v : ¬3∣n := by omega
  have ds : 9∣(chart hn hr).disc := dvd_trans (show 9∣243*n from ⟨27*n,by ring⟩) div
  have sign := Chart.sign (p:=chart hn hr) e ds
  have vt : 243∣243*n := dvd_mul_right _ _
  by_cases l : 9∣n-1 ∨ 9∣n+1
  · have c : IsCoprime (243*n) (n*e.x-27) := by
      have h := sign_mul sign l
      have a := Ramified.tri (by omega : ¬3∣n*e.x-27)
      have b : IsCoprime n (n*e.x-27) := by
        rw [show n*e.x-27= -(3^3)+n*e.x by ring]
        exact (Ramified.tri v).symm.pow_right.neg_right.add_mul_left_right _
      rw [show (243:ℤ)=3^5 by decide]
      exact a.pow_left.mul_left b
    refine Chart.safe pos inc div nz ym c tr ?_
    intro u x z
    apply (switch_case hn hr d (e:=u) _ l).1
    obtain ⟨k,h⟩ := x
    obtain ⟨j,a⟩ := z
    exact ⟨j-n*k,by linear_combination a-n*h⟩
  have j := sign_mul (T:=2) sign (by omega : 9∣n-2 ∨ 9∣n+2)
  rcases j with j|j
  · refine Chart.safe pos inc div nz ym isCoprime_one_right tr ?_
    intro u x z
    refine regular hn hr (T:=1) s (e:=u) (by simpa using z) isCoprime_one_left
      (three (reduce_residues hn hr (x:=u.x) s z).2.2.1) ?_ v (by have := vt.trans z;omega)
    have := times x
    norm_num
    omega
  refine Chart.safe pos inc div nz ym isCoprime_one_right.neg_right tr ?_
  intro u x z
  refine regular hn hr (T:= -1) s (e:=u) (by norm_num at z ⊢;exact z)
    isCoprime_one_left.neg_left ?_ ?_ v (by have := vt.trans z;omega)
  · apply lift_sign
    right
    simpa using (reduce_residues hn hr (x:=u.x) s z).2.2.1
  have := times x
  norm_num
  omega

theorem Ramified.safe {w : ℤ} (v : Ramified w) (s : v.chart.Usable) : v.chart.Safe :=
  Chart.safe_multiple (dvd_mul_right _ _) (v.path s)

#print axioms Ordinary.safe
#print axioms Ramified.safe

end ThreeCubesResearch.VT
