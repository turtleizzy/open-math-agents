import Dec30VTNine

/-! Place the factor of 27 on P for levels congruent to ±1 modulo nine.
This avoids forcing a ninth power of a Pell unit. -/
namespace ThreeCubesResearch.VT.Ordinary

open NX.Toric

set_option maxHeartbeats 1800000

variable {n r : ℤ}

theorem cube27 {P : ℤ} (h : 243∣P-27) : Local 3 P := by
  obtain ⟨i,t⟩ := h
  have g : Local 3 (1+9*i) := three ⟨i,by ring⟩
  rw [show P=3^3*(1+9*i) by linear_combination t]
  exact g.scale 3

theorem switch_target (hn : n≠0) (hr : r≠0) (d : 9∣r) {x V : ℤ}
    (a : 243∣V-(n*x-27)) :
    243∣(chart hn hr).P ((chart hn hr).shift x V) V-27 := by
  let p := chart hn hr
  obtain ⟨i,e⟩ := a
  obtain ⟨j,f⟩ := d
  have b : p.b-1=243*(-384*j^3*n^3) := by change b n r-1=_;unfold b;rw [f];ring
  have s : p.s=243*(108*j^3*n^2) := by change s n r=_;unfold s;rw [f];ring
  refine ⟨384*j^3*n^3*(p.b+1)*V-i-324*n^3*j^3*p.b*V,?_⟩
  unfold p at *
  linear_combination (Chart.cancellation (p:=chart hn hr) x V)
    -((chart hn hr).b+1)*V*b-e-3*n*(chart hn hr).b*V*s

theorem switch_case (hn : n≠0) (hr : r≠0) (d : 9∣r)
    {e : (chart hn hr).Unit} (y : 243*n∣e.y-(n*e.x-27))
    (i : 9∣n-1 ∨ 9∣n+1) :
    (chart hn hr).Qualifies e ∧ IsCoprime 3 e.y := by
  let p := chart hn hr
  have s : 3∣r := by omega
  have z : ¬3∣n := by omega
  have tri := Ramified.tri z
  obtain ⟨a,b,g,_⟩ := reduce_residues hn hr (x:=e.x) s y
  have j : 9∣p.disc := (show 9∣243*n by exact ⟨27*n,by ring⟩).trans (thick hn hr s)
  have u := sign_mul (Chart.sign e j) i
  have gt : 243∣e.y-(n*e.x-27) := (dvd_mul_right _ _).trans y
  have c := Ramified.tri (by omega : ¬3∣e.y)
  have w : IsCoprime n e.y := by
    obtain ⟨k,t⟩ := y
    rw [show e.y= -(3^3)+n*(e.x+243*k) by linear_combination t]
    exact tri.symm.pow_right.neg_right.add_mul_left_right _
  have h : p.Ready (p.U e) e.y := Chart.of_pell e.prop w (by omega)
  have ap : n∣p.P (p.U e) e.y-3^3 := by
    obtain ⟨j,l⟩ := b
    exact ⟨j-e.x,by unfold Chart.U p;linear_combination l⟩
  have bp : n∣p.b^2*e.y-(-3)^3 := by
    obtain ⟨j,l⟩ := a
    exact ⟨j+e.x,by unfold p;linear_combination l⟩
  have pa := (cube27 (switch_target hn hr d gt)).crt (away_cube ap tri tri) tri
  have p3 : Local 3 (p.b^2*e.y) := lift_sign (by unfold p;omega)
  have pb := p3.crt (away_cube bp tri.neg_left tri) tri
  exact ⟨⟨h,Chart.full_three h (compatible s) pa pb⟩,c⟩

#print axioms switch_case

end ThreeCubesResearch.VT.Ordinary
