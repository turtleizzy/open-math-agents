import Dec30VTRegular

/-! Use powers congruent to an odd multiple of a prescribed exponent. -/
namespace ThreeCubesResearch.VT

open NX.Toric

set_option maxHeartbeats 1600000

theorem Chart.progression27 {n m : ℤ} {p : Chart n} {e : p.Unit}
    (pos : 0 < e.x) (inc : 0 < e.y)
    (div : m∣p.disc) (nz : m≠0) (y : IsCoprime m e.y)
    (f : ∀ u : p.Unit, m∣u.x-e.x → m∣u.y-27 → p.Qualifies u) :
    Nonempty p.Path := by
  obtain ⟨j,h⟩ := select_odd e div nz y isCoprime_one_right
  refine ⟨⟨e,pos,inc,27*(2*j+1),54*m.natAbs,by omega,by
    have := Int.natAbs_pos.mpr nz;omega,?_⟩⟩
  intro i
  rw [show 27*(2*j+1)+54*m.natAbs*i=(2*(j+m.natAbs*i)+1)*27 by ring,pow_mul]
  let u := e^(2*(j+m.natAbs*i)+1)
  obtain ⟨a,b⟩ := odd_shift u div 13
  change m∣(u^27).x-u.x at a
  norm_num at b
  refine f _ ?_ ?_
  · have k : m∣u.x-e.x := (h i).1
    simpa only [sub_add_sub_cancel] using dvd_add a k
  have t : m∣27*(u.y-1) := dvd_mul_of_dvd_right (h i).2 _
  simpa only [mul_sub,mul_one,sub_add_sub_cancel] using dvd_add b t

namespace Ordinary

variable {n r : ℤ} (hn : n≠0) (hr : r≠0)
include hn hr

theorem regular {T : ℤ} (s : 3∣r) {e : (chart hn hr).Unit}
    (y : 243*n∣e.y-T^3) (c : IsCoprime T n)
    (j : Local 3 ((chart hn hr).b^2*e.y))
    (i : 9 ∣ n*e.x-T^3-1 ∨ 9 ∣ n*e.x-T^3+1)
    (v : ¬3∣n) (b : e.y≠0) : (chart hn hr).Qualifies e := by
  let p := chart hn hr
  have z : IsCoprime n e.y := by
    obtain ⟨u,h⟩ := y
    rw [show e.y=T^3+n*(243*u) by linear_combination h]
    exact (c.symm.pow_right).add_mul_left_right _
  have q : p.Ready (p.U e) e.y := Chart.of_pell e.prop z b
  obtain ⟨a,d,_,l⟩ := reduce_residues hn hr (x:=e.x) s y
  have w := Ramified.tri v
  have d' : n∣p.P (p.U e) e.y-(-T)^3 := by rw [show p.P (p.U e) e.y-(-T)^3=p.P (p.U e) e.y+T^3 by ring];exact d
  have i' : Local 3 (p.P (p.U e) e.y) := by
    apply lift_sign
    unfold Chart.U
    unfold p
    omega
  exact ⟨q,Chart.full_three q (compatible s)
    (i'.crt (away_cube d' c.neg_left w) w) (j.crt (away_cube a c w) w)⟩

theorem zero_case (s : 3∣r) {e : (chart hn hr).Unit}
    (y : 243*n∣e.y-1) (l : 9∣n) : (chart hn hr).Qualifies e := by
  let p := chart hn hr
  have b : e.y≠0 := by
    have d : 3∣243*n := ⟨81*n,by ring⟩
    have := d.trans y
    omega
  have z : IsCoprime n e.y := by
    obtain ⟨u,h⟩ := y
    rw [show e.y=1+n*(243*u) by linear_combination h]
    exact isCoprime_one_right.add_mul_left_right _
  have q : p.Ready (p.U e) e.y := Chart.of_pell e.prop z b
  obtain ⟨a,d,_⟩ := reduce_residues hn hr (x:=e.x) s y
  have d' : n∣ -p.P (p.U e) e.y-1 := by
    rw [show -p.P (p.U e) e.y-1= -(p.P (p.U e) e.y+1) by ring]
    exact dvd_neg.mpr d
  exact ⟨q,Chart.lift_full (p:=p) (e:=e) (by omega)
    (assemble q (by simpa using (deep l d').neg) (deep l a))⟩

#print axioms regular
#print axioms zero_case

end Ordinary

end ThreeCubesResearch.VT
