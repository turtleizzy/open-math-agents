import Dec30VTEval

/-! In a split reduction the two linear labels give two binomials with distinct roots. -/
namespace ThreeCubesResearch.VT

open Pell.Solution₁

set_option maxHeartbeats 1800000

variable {n : ℤ} (q : Chart n)

def Chart.T := q.b*(n*q.s-q.a)

theorem Chart.diff : q.T^2-n^2*q.disc=q.a^3*q.b := by
  unfold T disc
  linear_combination n*q.a*q.b*q.root-q.a^2*q.b*q.gap

theorem Chart.lin (e : q.Unit) : q.P (q.U e) e.y=n*e.x+q.T*e.y := by
  unfold P U shift T
  ring

variable {p : ℕ} [hp : Fact p.Prime] {r : ZMod p}

theorem Chart.split (hr : r^2=q.disc) (e : q.Unit) :
    2*r*ev r e*q.P (q.U e) e.y =
        (n*r+q.T)*(ev r e)^2+(n*r-q.T) ∧
    2*r*ev r e*((q.b^2*e.y:ℤ):ZMod p)=(q.b:ZMod p)^2*((ev r e)^2-1) := by
  have v := ev_inv hr e
  unfold ev at *
  rw [q.lin]
  push_cast
  constructor
  · linear_combination (n*r-q.T)*v
  linear_combination -(q.b:ZMod p)^2*v

theorem Chart.targets (hr : r^2=q.disc)
    (a : (q.a:ZMod p)≠0) (b : (q.b:ZMod p)≠0) :
    (n*r+q.T)≠0 ∧ (n*r-q.T)≠0 := by
  have i := congrArg (Int.cast (R:=ZMod p)) q.diff
  push_cast at i
  have z : (n*r+q.T)*(n*r-q.T)= -(q.a:ZMod p)^3*q.b := by
    linear_combination -i+(n:ZMod p)^2*hr
  have y : (n*r+q.T)*(n*r-q.T)≠0 :=
    z.trans_ne (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 a)) b)
  exact ⟨left_ne_zero_of_mul y,right_ne_zero_of_mul y⟩

theorem targets {e : ℕ} {x y z r b : ZMod p} (d : 3 ∣ p-1)
    (l : (2:ZMod p)≠0) (rn : r≠0) (bn : b≠0) (xn : x≠0) (yn : y≠0)
    (zn : z≠0) (xy : x+y≠0) (ep : 0<e) (es : 1000000*e^2<p) :
    ∃ u A B : ZMod p, u≠0 ∧ A≠0 ∧ B≠0 ∧
      x*(z^2*u^e)+y = 2*r*z*A^3 ∧ b^2*(z^2*u^e-1)=2*r*z*B^3 := by
  obtain ⟨k,w⟩ := d
  have g := hp.out.one_le
  have dif : -y/(x*z^2)≠1/z^2 := by
    intro h
    field_simp at h
    exact xy (by linear_combination -h)
  obtain ⟨u,A,B,i,j,t,v,a⟩ := ST.pair (by omega : 3*k+1=p) ep es
    (div_ne_zero (mul_ne_zero xn zn) (mul_ne_zero l rn))
    (div_ne_zero (mul_ne_zero (pow_ne_zero 2 bn) zn) (mul_ne_zero l rn))
    (div_ne_zero (neg_ne_zero.mpr yn) (mul_ne_zero xn (pow_ne_zero 2 zn)))
    (div_ne_zero one_ne_zero (pow_ne_zero 2 zn)) dif
  refine ⟨u,A,B,i,j,t,?_,?_⟩
  · rw [←v]
    field_simp
    ring
  rw [←a]
  field_simp

#print axioms Chart.targets
#print axioms targets

end ThreeCubesResearch.VT
