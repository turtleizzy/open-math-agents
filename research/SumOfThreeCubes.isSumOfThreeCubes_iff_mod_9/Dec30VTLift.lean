import Dec30VTHard
import Dec30NXFCRT

/-! Individual local cubes from the two linear factors. -/
namespace ThreeCubesResearch.VT

open NX.Toric

set_option maxHeartbeats 1800000

theorem assemble {n U V : ℤ} {p : Chart n} (h : p.Ready U V)
    (i : Local n (p.P U V)) (j : Local n (p.b^2 * V)) :
    Full n (p.A U V) (p.B U V) (p.C U V) (p.D U V) := by
  obtain ⟨a,b,c⟩ := (p.row U V).nz h.nonzero
  refine ⟨⟨a,?_⟩,⟨b,?_⟩,⟨c,?_⟩⟩
  · rw [Chart.A,mul_comm]; exact i.scale U
  · rw [Chart.B,mul_comm]; exact j.scale _
  apply Local.unscale _ p.base.symm
  rw [show p.b^3*p.C U V=p.k^3*((p.P U V*p.P U V)*
      ((p.b^2*V)*(p.b^2*V))) by unfold Chart.C;ring]
  exact ((i.mul i).mul (j.mul j)).scale p.k

theorem lift_sign {x : ℤ} (a : 9 ∣ x-1 ∨ 9 ∣ x+1) : Local 3 x := by
  rcases a with i|i
  · exact three i
  simpa using (three (by omega : 9 ∣ -x-1)).neg

namespace Ramified

variable {w : ℤ} (r : Ramified w)

theorem residues : (r.u:ZMod 9)=2*(w:ZMod 9) ∧ (r.t:ZMod 9)=2*(w:ZMod 9)^2+1 := by
  obtain ⟨m,h⟩ := r.tune
  obtain ⟨j,l⟩ := quad r.unit
  let i := 1+2*j+3*w*m
  have z : r.u*w+1=3*i := by unfold i;linear_combination w*h+2*l
  have v : r.t=3*i-9*i^2+9*i^3 := by
    have a := r.root
    rw [show r.u*w=3*i-1 by omega] at a
    linarith
  have k : 9∣r.t-(2*w^2+1) :=
    ⟨i^3-i^2+m*w,by linear_combination v-z+w*h⟩
  have t := (ZMod.intCast_eq_intCast_iff (2*w) r.u 9).mpr
    (Int.modEq_iff_dvd.mpr (by simpa using r.tune))
  have b := (ZMod.intCast_eq_intCast_iff (2*w^2+1) r.t 9).mpr
    (Int.modEq_iff_dvd.mpr (by simpa using k))
  push_cast at t b
  exact ⟨t.symm,b.symm⟩

private theorem table : ∀ w : ZMod 9, 3*w≠0 →
    let u := 2*w
    let t := 2*w^2+1
    let a := 16*t-5
    let b := 43-128*t
    let c := 11-32*t
    (4*u^3*w^2*b)^2-(8*u^3*w*c)*a*b= -b^4 := by
  decide +kernel

theorem cast_disc : (r.chart.disc:ZMod 9)= -(r.b:ZMod 9)^4 := by
  have y : 3*(w:ZMod 9) ≠ 0 := by
    intro z
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*w) 9).mp (by push_cast;exact z)
    have := r.unit
    norm_num at e
    omega
  change (((r.s*r.b)^2-r.l*r.a*r.b:ℤ):ZMod 9)=_
  unfold s l a b c
  push_cast
  rw [r.residues.1,r.residues.2]
  exact table _ y

private theorem circle : ∀ x y : ZMod 9, x^2+y^2=1 → 3*y≠0 →
    3*x=0 ∧ (y=1 ∨ y= -1) := by
  decide +kernel

private theorem triple {x : ℤ} : (3:ZMod 9)*x=0 ↔ 3∣x := by
  rw [show (3:ZMod 9)*x=((3*x:ℤ):ZMod 9) by push_cast;rfl,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

variable {r} {x V : ℤ}

theorem at_three (sol : x^2-r.chart.disc*V^2=1) (v : IsCoprime (3:ℤ) V) :
    3∣x ∧ (9∣r.b^2*V-1 ∨ 9∣r.b^2*V+1) := by
  have h := congrArg (Int.cast (R:=ZMod 9)) sol
  push_cast at h
  rw [r.cast_disc] at h
  have i : IsCoprime (3:ℤ) r.b := r.chart.base.of_mul_left_left
  let z := r.b^2*V
  have a : ¬ 3∣z := by
    obtain ⟨u,w,k⟩ := (i.pow_right (n:=2)).mul_right v
    rintro ⟨t,e⟩
    change r.b^2*V=3*t at e
    rw [e] at k
    have y : 3∣(1:ℤ) := ⟨u+w*t,by linear_combination -k⟩
    exact absurd y (by decide)
  obtain ⟨d,q⟩ := circle (x:ZMod 9) (z:ZMod 9)
    (by unfold z;push_cast;linear_combination h) (mt triple.mp a)
  refine ⟨triple.mp d,?_⟩
  rcases q with q|q
  · left
    have i := (ZMod.intCast_zmod_eq_zero_iff_dvd (z-1) 9).mp (by push_cast;rw [q];ring)
    exact i
  right
  have i := (ZMod.intCast_zmod_eq_zero_iff_dvd (z+1) 9).mp (by push_cast;rw [q];ring)
  exact i

theorem local_row (sol : x^2-r.chart.disc*V^2=1) (v : IsCoprime 3 V)
    (g : w ∣ V-9) :
    let p := r.chart
    let U := p.shift x V
    p.Ready U V ∧ Full (3*w) (p.A U V) (p.B U V) (p.C U V) (p.D U V) := by
  let p := r.chart
  let U := p.shift x V
  obtain ⟨m,i⟩ := g
  have wv : IsCoprime w V := by
    have b : IsCoprime w 9 := by
      rw [show (9:ℤ)=3^2 by decide]
      exact (tri r.unit).symm.pow_right
    rw [show V=9+w*m by linarith]
    exact b.add_mul_left_right m
  have nv : V≠0 := by
    obtain ⟨u,t,b⟩ := v
    intro e;rw [e] at b;omega
  have h : p.Ready U V := Chart.of_pell sol (v.mul_left wv) nv
  obtain ⟨k,d⟩ := at_three sol v
  have b : w∣r.b^2*V-1 := by
    let j := 128*r.u^3*w^2
    have y : 3*r.b=1-w*j := by unfold j;linear_combination r.values.2.1
    exact ⟨r.b^2*m-j*(3*r.b+1),
      by linear_combination r.b^2*i+(3*r.b+1)*y⟩
  have c : w ∣ -p.P U V-1 := by
    obtain ⟨v',e⟩ := b
    exact ⟨v'-3*(x-3*r.s*r.b*V),by
      unfold U p
      linear_combination e - r.cancellation x V⟩
  have l : 9∣p.P U V+r.b^2*V := by
    obtain ⟨t,e⟩ := k
    exact ⟨w*(t-r.s*r.b*V),by
      unfold U p;linear_combination r.cancellation x V+3*w*e⟩
  have e : Local 3 (p.P U V) := lift_sign (by omega)
  have f : Local w (p.P U V) := by simpa using (away c (tri r.unit)).neg
  exact ⟨h,assemble h (e.crt f (tri r.unit))
    ((lift_sign d).crt (away b (tri r.unit)) (tri r.unit))⟩

#print axioms cast_disc
#print axioms at_three
#print axioms local_row

end Ramified

end ThreeCubesResearch.VT
