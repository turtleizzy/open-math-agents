import Dec30VTPath
import Dec30VTChart

/-! The ordinary chart supplies local cubes in the five remaining allowed residue classes. -/
namespace ThreeCubesResearch.VT

open NX.Toric

set_option maxHeartbeats 1600000

namespace Chart

variable {n : ℤ} {p : Chart n}

theorem full_three {x V : ℤ} (h : p.Ready (p.shift x V) V)
    (c : IsCoprime 3 p.b) (i : Local (3*n) (p.P (p.shift x V) V))
    (j : Local (3*n) (p.b^2 * V)) :
    Full (3*n) (p.A (p.shift x V) V) (p.B (p.shift x V) V) (p.C (p.shift x V) V)
      (p.D (p.shift x V) V) := by
  let U := p.shift x V
  obtain ⟨a,b,z⟩ := (p.row U V).nz h.nonzero
  refine ⟨⟨a,?_⟩,⟨b,?_⟩,⟨z,?_⟩⟩
  · rw [A,mul_comm (p.P _ _)]; exact i.scale U
  · rw [B,mul_comm (p.b^2*V)]; exact j.scale _
  apply Local.unscale _ (c.mul_left p.base).symm
  change Local _ (p.b^3*p.C U V)
  rw [show p.b^3*p.C U V=p.k^3*((p.P U V*p.P U V)*
      ((p.b^2*V)*(p.b^2*V))) by unfold C;ring]
  exact ((i.mul i).mul (j.mul j)).scale p.k

theorem cancellation (x V : ℤ) :
    p.P (p.shift x V) V+p.b^2*V=n*(x-3*p.s*p.b*V) := by
  unfold P shift
  linear_combination -p.b*V*p.gap

theorem sign (u : p.Unit) (d : 9 ∣ p.disc) : 9 ∣ u.x-1 ∨ 9 ∣ u.x+1 := by
  have i : 9 ∣ u.x^2-1 := by
    rw [show u.x^2-1=p.disc*u.y^2 by linarith [u.prop]]
    exact dvd_mul_of_dvd_left d _
  have z : (u.x:ZMod 9)^2=1 := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd (u.x^2-1) 9).mpr i
    push_cast at e
    exact sub_eq_zero.mp e
  have g : ∀ x : ZMod 9, x^2=1 → x=1 ∨ x= -1 := by decide +kernel
  rcases g _ z with h|h
  · left
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [h];ring
  right
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw [h];ring

end Chart

namespace Ordinary

variable {n r : ℤ} (hn : n≠0) (hr : r≠0)


theorem compatible : 3 ∣ r → IsCoprime 3 (b n r) := by
  rintro ⟨t,e⟩
  exact ⟨128*t*r^2*n^3,1,by unfold b;linear_combination -128*r^2*n^3*e⟩

include hn hr

theorem thick (s : 3∣r) : 243*n ∣ (chart hn hr).disc := by
  rw [determinant hn hr]
  obtain ⟨t,rfl⟩ := s
  exact ⟨-t^3*b n (3*t)*(16*(a n (3*t))^2+7*a n (3*t)*b n (3*t)+(b n (3*t))^2),
    by ring⟩

theorem reduce_residues {x V T : ℤ} (s : 3∣r) (h : 243*n∣V-T) :
    n ∣ (chart hn hr).b^2*V-T ∧ n ∣ (chart hn hr).P ((chart hn hr).shift x V) V+T ∧
    9 ∣ (chart hn hr).b^2*V-T ∧ 9 ∣ (chart hn hr).P ((chart hn hr).shift x V) V-(n*x-T) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨i,hi⟩ := s
  have g : (chart hn hr).b-1=n*(-128*r^3*n^2) := by change b n r-1=_; unfold b; ring
  have e : (chart hn hr).b-1=9*(-384*i^3*n^3) := by rw [g,hi]; ring
  have u : n ∣ (chart hn hr).b^2*V-T := ⟨243*z+(-128*r^3*n^2)*((chart hn hr).b+1)*V,
    by linear_combination hz+((chart hn hr).b+1)*V*g⟩
  have v : 9 ∣ (chart hn hr).b^2*V-T := ⟨27*n*z+(-384*i^3*n^3)*((chart hn hr).b+1)*V,
    by linear_combination hz+((chart hn hr).b+1)*V*e⟩
  have l := Chart.cancellation (p:=chart hn hr) x V
  refine ⟨u,?_,v,?_⟩
  · obtain ⟨k,hk⟩ := u
    exact ⟨x-3*(chart hn hr).s*(chart hn hr).b*V-k,by linear_combination l-hk⟩
  obtain ⟨k,hk⟩ := v
  have t : (chart hn hr).s=36*r^3*n^2 := rfl
  exact ⟨-12*n^3*r^3*(chart hn hr).b*V-k,by linear_combination l-hk-3*n*(chart hn hr).b*V*t⟩

theorem triple_case {V : ℤ} (s : 3∣r) (h : 243*n∣V-27) : Local 3 ((chart hn hr).b^2*V) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨i,hi⟩ := s
  let v := 1+9*n*z
  have e : (chart hn hr).b-1=9*(-384*i^3*n^3) := by change b n r-1=_;unfold b;rw [hi];ring
  have g : 9 ∣ (chart hn hr).b^2*v-1 :=
    ⟨n*z+(-384*i^3*n^3)*((chart hn hr).b+1)*v,by unfold v;linear_combination ((chart hn hr).b+1)*(1+9*n*z)*e⟩
  have k : V=3^3*v := by unfold v;linear_combination hz
  rw [k,←mul_assoc,mul_comm ((chart hn hr).b^2),mul_assoc]
  exact (three g).scale 3

#print axioms reduce_residues
#print axioms triple_case

end Ordinary

end ThreeCubesResearch.VT
