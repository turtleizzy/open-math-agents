import Dec27GEAngleFinite
import Dec27GESeparatedGood

/-! Hensel lifting for the three smooth residues of the norm-21 angle. -/

namespace ThreeCubesResearch.Dec27GE.Angle
open Polynomial PairSumFibers
open Separated (power_lift)

variable {p : ℕ} [Fact p.Prime]

def Near (p : ℕ) [Fact p.Prime] (m : ℤ) : Prop :=
  ∃ a t u v : ℤ_[p], F a t u v=m

private theorem near_diagonal {m : ℤ} {b c : ZMod p}
    (h : 9*(b^3+827584*c^3)=m) (nz : b≠0 ∨ 827584*c≠0)
    (h3 : (3:ZMod p)≠0) : Near p m := by
  have h9 : (9:ZMod p)≠0 := by rw [show (9:ZMod p)=3^2 by ring];exact pow_ne_zero _ h3
  rcases nz with hb|hc
  · obtain ⟨a,ha⟩ := power_lift 9 (m-7448256*(c.val:ℤ)^3) 3 b
      (by push_cast;rw [ZMod.natCast_zmod_val];linear_combination h)
      (by simpa using h9) (by simpa using h3) hb
    refine ⟨a+64*(c.val:ℤ_[p]),3*(c.val:ℤ_[p]),1,1,?_⟩
    rw [diagonal]
    push_cast at ha
    linear_combination ha
  · have hh := (mul_ne_zero_iff.mp hc)
    have hd : (7448256:ZMod p)≠0 := by
      rw [show (7448256:ZMod p)=9*827584 by ring]
      exact mul_ne_zero h9 hh.1
    obtain ⟨d,hd⟩ := power_lift 7448256 (m-9*(b.val:ℤ)^3) 3 c
      (by push_cast;rw [ZMod.natCast_zmod_val];linear_combination h)
      (by simpa using hd) (by simpa using h3) hh.2
    refine ⟨(b.val:ℤ_[p])+64*d,3*d,1,1,?_⟩
    rw [diagonal]
    push_cast at hd
    linear_combination hd

private theorem near_small {m : ℤ} {a t : ZMod p}
    (h : F a t 1 0=m) (nz : (m:ZMod p)≠0) (h3 : (3:ZMod p)≠0) :
    Near p m := by
  let c : ℤ := F a.val t.val 1 0
  have he : (c:ZMod p)=m := by
    unfold c
    rw [small] at h ⊢
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    exact h
  obtain ⟨r,hr⟩ := power_lift c m 3 (1:ZMod p) (by simpa using he)
    (by rw [he];exact nz) (by simpa using h3) one_ne_zero
  refine ⟨r*a.val,r*t.val,1,0,?_⟩
  rw [homogeneous,mul_comm]
  unfold c at hr
  rw [small] at hr ⊢
  push_cast at hr
  exact hr

private theorem near_zero {m : ℤ} {u : ZMod p} (hz : (m:ZMod p)=0) (hp : 5<p)
    (h : u^2-6*u+21=0) (hu : u≠0) (hh : 2*u-6≠0) : Near p m := by
  let G : ℤ[X] := 20*(X^2-6*X+21)*(X^2-3*X+21)*(X^2+9*X+21)-C m
  let d : ℤ := u.val
  have ev : G.eval d=20*(d^2-6*d+21)*(d^2-3*d+21)*(d^2+9*d+21)-m := by
    simp [G]
  have de : G.derivative.eval d=
      20*(2*d-6)*(d^2-3*d+21)*(d^2+9*d+21)+
      20*(d^2-6*d+21)*(2*d-3)*(d^2+9*d+21)+
      20*(d^2-6*d+21)*(d^2-3*d+21)*(2*d+9) := by
    simp [G,derivative_mul,derivative_pow]
    ring
  have nz (a : ℕ) (ha : 0<a) (lt : a<p) : (a:ZMod p)≠0 :=
    fun e => Nat.not_dvd_of_pos_of_lt ha lt ((ZMod.natCast_eq_zero_iff a p).mp e)
  have h3 : (3:ZMod p)≠0 := nz 3 (by decide) (by omega)
  have h4 : (4:ZMod p)≠0 := nz 4 (by decide) (by omega)
  have h5 : (5:ZMod p)≠0 := nz 5 (by decide) hp
  have h20 : (20:ZMod p)≠0 := by
    rw [show (20:ZMod p)=4*5 by ring]
    exact mul_ne_zero h4 h5
  have h15 : (15:ZMod p)≠0 := by
    rw [show (15:ZMod p)=3*5 by ring]
    exact mul_ne_zero h3 h5
  have hd : (d:ZMod p)=u := by simp [d]
  obtain ⟨w,hw,_⟩ := hensel_simple (p:=p) G d
    (by rw [ev]; push_cast; rw [hd,h,hz];ring)
    (by
      rw [de]
      push_cast
      rw [hd,h,show u^2-3*u+21=3*u by linear_combination h,
        show u^2+9*u+21=15*u by linear_combination h]
      simp only [mul_zero,zero_mul,add_zero]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h20 hh) (mul_ne_zero h3 hu))
        (mul_ne_zero h15 hu))
  refine ⟨0,1,w,1,?_⟩
  rw [sextic]
  exact sub_eq_zero.mp (by simpa [G,map_ofNat] using hw)

theorem near_good (hp : 5≤p) (m : ℤ) : Near p m := by
  have h3 : (3:ZMod p)≠0 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega)
      ((ZMod.natCast_eq_zero_iff 3 p).mp h)
  rcases finite hp (m:ZMod p) with ⟨b,c,h,nz⟩|⟨a,t,h,nz⟩|⟨hz,lt,u,h,hu,hh⟩
  · exact near_diagonal h nz h3
  · exact near_small h nz h3
  · exact near_zero hz lt h hu hh

#print axioms near_good

end ThreeCubesResearch.Dec27GE.Angle
