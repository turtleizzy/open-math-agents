import Dec30VTTarget

/-! A sufficiently long period suffices for simultaneous cubic residues along any fixed stride. -/
namespace ThreeCubesResearch.VT

open Pell.Solution₁

set_option maxHeartbeats 1800000

variable {n m : ℤ} {q : Chart n} {p e M : ℕ} [hp : Fact p.Prime] {r : ZMod p}

private theorem cancel {k w a : ZMod p} (kn : k≠0) (wn : w≠0) (an : a≠0)
    (f : k*w^3*(m:ZMod p)=k*a^3) : WT.Good p m := by
  have h : (a/w)^3=(m:ZMod p) := by
    rw [div_pow,div_eq_iff (pow_ne_zero 3 wn)]
    apply mul_left_cancel₀ kn
    rw [←f]
    ring
  exact ⟨h.symm.trans_ne (pow_ne_zero _ (div_ne_zero an wn)),_,h⟩

namespace Chart

def Hit (q : Chart n) (p : ℕ) (v : q.Unit) :=
  WT.Good p (q.P (q.U v) v.y) ∧ WT.Good p (q.b^2*v.y)

theorem hit {g : q.Unit} (hr : r^2=q.disc)
    (l : (2:ZMod p)≠0) (rn : r≠0)
    {u w z A B : ZMod p} (wn : w≠0) (zn : z≠0) (an : A≠0) (bn : B≠0)
    (gz : ev r g=z*w^3) (a : u^e=(w^2)^3)
    (h : (n*r+q.T)*(z^2*u^e)+(n*r-q.T) = 2*r*z*A^3)
    (i : (q.b:ZMod p)^2*(z^2*u^e-1) = 2*r*z*B^3) : q.Hit p g := by
  obtain ⟨j,k⟩ := q.split hr g
  rw [gz] at j k
  rw [a] at h i
  have c : 2*r*z≠0 := mul_ne_zero (mul_ne_zero l rn) zn
  refine ⟨cancel c wn an ?_,cancel c wn bn ?_⟩
  · linear_combination j+h
  linear_combination k+i

theorem hit_shift (hr : r^2=q.disc) (d : 3∣p-1)
    (l : (2:ZMod p)≠0) (rn : r≠0) (a : (q.a:ZMod p)≠0) (b : (q.b:ZMod p)≠0)
    (v : (n:ZMod p)≠0) (mp : 0<M) (E : q.Unit)
    (long : ∀ j : ℕ, j ∣ p-1 → ev r (E^2) ^ j=1 → (3000*M)^2*p< j^2)
    (g : q.Unit) : ∃ j : ℕ, q.Hit p (g*E^(M*j)) := by
  obtain ⟨e,ep,es,h⟩ := stride_cube (ev_nz hr _) mp long
  obtain ⟨x,y⟩ := q.targets hr a b
  have t : (n*r+q.T)+(n*r-q.T)≠0 := by
    rw [show (n*r+q.T)+(n*r-q.T)=2*n*r by ring]
    exact mul_ne_zero (mul_ne_zero l v) rn
  obtain ⟨u,A,B,un,an,bn,f,i⟩ :=
    VT.targets d l rn b x y (ev_nz hr g) t ep es
  obtain ⟨j,c⟩ := h _ un
  have z : u^e=((ev r E ^(M*j))^2)^3 := by
    rw [c,ev_pow hr,←pow_mul,←pow_mul,←pow_mul,←pow_mul]
    congr 1
    ring
  refine ⟨3*j,hit hr l rn (pow_ne_zero (M*j) (ev_nz hr E))
    (ev_nz hr g) an bn ?_ z f i⟩
  rw [ev_mul hr,ev_pow hr,←pow_mul,show M*(3*j)=M*j*3 by ring]

#print axioms hit_shift

end Chart

end ThreeCubesResearch.VT
