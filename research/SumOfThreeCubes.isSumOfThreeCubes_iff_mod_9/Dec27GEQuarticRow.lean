import Dec27GEQuarticSeven
import Dec27GESecond
import Mathlib.Tactic.IntervalCases

/-! At hard odd cubefree levels a simple-pole split transfer has a restricted pair sum. -/
namespace ThreeCubesResearch.Dec27GE.Quartic
open ThreeCubesResearch.GUSplit ThreeCubesResearch.Dec27GE.Quadratic

theorem row {x y z m : ℤ} {B C t p : ℚ}
    (hp : Row (-(x+y)) (x-y) z C t)
    (hb : 3*C*t=((-(x+y):ℤ):ℚ)+2*B)
    (hr : let A := ((-(x+y):ℤ):ℚ)
          (3*p)^4+6*A*C*(3*p)^2+8*A^2*B*(3*p)-3*A^2*C^2=0)
    (em : x^3+y^3+z^3=m) (hm : m%9=3) (hc : CubeFree4 m) :
    (∃ S : ℤ, x+y= -(S^2)) ∧ m%7≠4 ∧ m%7≠2 := by
  obtain ⟨b,h,a,rfl,hd,_,hs,hr',hz,ea⟩ := row_lattice hp
  let d : ℤ := t.den
  let c := t.num
  change 0<d at hd
  change -(x+y)=d^2*h at hs
  change x-y= -c*a at hr'
  change z=b+3*h*c^2 at hz
  change d*a=3*(b+2*h*c^2) at ea
  let v := d*y-3*h*c^3
  have ev : 2*v+d^3*h=3*b*c := by
    unfold v
    linear_combination -d*hs-d*hr'+c*ea
  have e : 4*m=Level b c d h := by
    rw [level_identity (c:=c) ea,←hz,←hs,←hr',←em]
    ring
  have hd' : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
  have et : t*d=c := by
    have en := Rat.num_div_den t
    change (c:ℚ)/d=t at en
    exact (div_eq_iff hd').mp en |>.symm
  dsimp only at hr
  rw [hs] at hb hr
  push_cast at hb hr
  have ev' : 2*(v:ℚ)+d^3*(h:ℚ)=3*b*(c:ℚ) := by exact_mod_cast ev
  have hv : (v:ℚ)=d*B := by
    linear_combination (ev'+(d:ℚ)*hb-3*(b:ℚ)*et)/2
  have rt : Root h b v (3*p/d) := by
    unfold Root
    rw [hv]
    field_simp
    linear_combination hr
  obtain ⟨H,_,hH,_⟩ := square rt e hm hc
  refine ⟨⟨d*H,?_⟩,obstruction rt e hm hc ev ea⟩
  rw [hH] at hs
  linear_combination -hs


theorem chart {x y z m : ℤ} {h r p t : ℚ}
    (hp : p≠0) (hh : h≠0) (hs : ((-(x+y):ℤ):ℚ)=p^2/h)
    (hl : 3*(-h*(8*r+1))*t=p^2/h+2*(h^2*f r/p))
    (hz : (z:ℚ)= -h*(8*r+1)+3*(p^2/h)*t^2)
    (hd : (x:ℚ)-y= -t*(-h*(8*r+1)+2*z))
    (em : x^3+y^3+z^3=m) (hm : m%9=3) (hc : CubeFree4 m) :
    (∃ S : ℤ, x+y= -(S^2)) ∧ m%7≠4 ∧ m%7≠2 := by
  apply row (B:=h^2*f r/p) (C:= -h*(8*r+1)) (t:=t) (p:=p) _ _ _ em hm hc
  · unfold Row
    rw [hs]
    exact ⟨hz,by push_cast; exact hd⟩
  · rw [hs]
    exact hl
  · rw [hs]
    exact ThreeCubesResearch.Dec27GE.Second.quartic p h r hp hh

theorem example93 :
    ((-5:ℤ)^3+(-5)^3+7^3=93 ∧ Row 10 0 7 7 0) ∧
    ¬ ∃ x y z : ℤ, ∃ h r p t : ℚ,
      p≠0 ∧ h≠0 ∧ ((-(x+y):ℤ):ℚ)=p^2/h ∧
      3*(-h*(8*r+1))*t=p^2/h+2*(h^2*f r/p) ∧
      (z:ℚ)= -h*(8*r+1)+3*(p^2/h)*t^2 ∧
      (x:ℚ)-y= -t*(-h*(8*r+1)+2*z) ∧ x^3+y^3+z^3=93 := by
  constructor
  · norm_num [Row]
  rintro ⟨x,y,z,h,r,p,t,hp,hh,hs,hl,hz,hd,em⟩
  have hc : CubeFree4 93 := by
    intro u hu
    have bound := Int.natAbs_le_of_dvd_ne_zero hu (by decide)
    have le : u^3 ≤ 372 := by omega
    have ge : -372 ≤ u^3 := by omega
    have mono := (show Odd (3:ℕ) from ⟨1,rfl⟩).strictMono_pow (R:=ℤ)
    have lb : -8<u := mono.lt_iff_lt.mp (by linarith)
    have ub : u<8 := mono.lt_iff_lt.mp (by linarith)
    interval_cases u <;> norm_num at hu <;> norm_num
  exact (chart hp hh hs hl hz hd em (by decide) hc).2.2 (by decide)

end ThreeCubesResearch.Dec27GE.Quartic
#print axioms ThreeCubesResearch.Dec27GE.Quartic.chart
#print axioms ThreeCubesResearch.Dec27GE.Quartic.example93
#print axioms ThreeCubesResearch.Dec27GE.Quartic.row
