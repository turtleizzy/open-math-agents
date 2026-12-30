import Dec30VTDetect
import Dec30PellGridShift

/-! Multiplicative reduction of a Pell unit and a stride preserving the cube class. -/
namespace ThreeCubesResearch.VT

open Pell.Solution₁ PellGrid

set_option maxHeartbeats 1600000

variable {d : ℤ} {p : ℕ} [hp : Fact p.Prime] {r : ZMod p}

def ev (r : ZMod p) (e : Pell.Solution₁ d) := (e.x:ZMod p)+r*e.y

theorem ev_mul (hr : r^2=d) (e f : Pell.Solution₁ d) : ev r (e*f) = ev r e * ev r f := by
  simp only [ev,x_mul,y_mul]
  push_cast
  linear_combination -(e.y:ZMod p)*f.y*hr

theorem ev_pow (hr : r^2=d) (e : Pell.Solution₁ d) (j : ℕ) : ev r (e^j) = ev r e ^ j := by
  induction j with
  | zero => simp [ev]
  | succ j ih => rw [pow_succ,ev_mul hr,ih,pow_succ]

theorem ev_inv (hr : r^2=d) (e : Pell.Solution₁ d) : ev r e * ev (-r) e = 1 := by
  have u := congrArg (Int.cast (R:=ZMod p)) e.prop
  push_cast at u
  unfold ev
  linear_combination u - (e.y:ZMod p)^2*hr

theorem ev_nz (hr : r^2=d) (e : Pell.Solution₁ d) : ev r e≠0 :=
  left_ne_zero_of_mul ((ev_inv hr e).trans_ne one_ne_zero)

theorem ev_return (hr : r^2=d) (e : Pell.Solution₁ d)
    (v : (2:ZMod p)*r*e.y≠0) (j : ℕ) (w : ev r e ^ j=1) :
    p ∣ (lucas e.x j).natAbs := by
  have a : ev r e+ev (-r) e=2*(e.x:ZMod p) := by unfold ev;ring
  have b := ev_inv hr e
  have h := lucas_id a b j
  have t := congrArg (fun x => x^j) b
  simp only [mul_pow,w,one_pow,one_mul] at t
  have c : ev r e-ev (-r) e=2*r*e.y := by unfold ev;ring
  rw [w,t,c,sub_self] at h
  have z : (lucas e.x j:ZMod p)=0 := (mul_eq_zero.mp h.symm).resolve_left v
  simpa only [Int.natAbs_natCast] using
    (Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z))

theorem stride_cube {M : ℕ} {y : ZMod p} (n : y≠0) (k : 0< M)
    (w : ∀ j : ℕ, j ∣ p-1 → y ^ j=1 → (3000*M)^2*p< j^2) :
    ∃ e : ℕ, 0< e ∧ 1000000*e^2< p ∧
      ∀ x : ZMod p, x≠0 → ∃ j : ℕ, x^e=(y^(M*j))^3 := by
  have a := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one n)
  have i := w _ a (pow_orderOf_eq_one y)
  have z := hp.out.one_lt
  obtain ⟨d,t⟩ := a
  have m : 0< orderOf y := Nat.pos_of_dvd_of_pos ⟨d,t⟩ (by omega : 0< p-1)
  let : NeZero (orderOf y) := ⟨m.ne'⟩
  obtain ⟨u,v⟩ := short_exponent k z t.symm i
  refine ⟨3*M*d,u,v,?_⟩
  intro x hx
  have j : (x^d)^(orderOf y)=1 := by
    rw [←pow_mul,mul_comm,←t,ZMod.pow_card_sub_one_eq_one hx]
  obtain ⟨b,_,l⟩ := (IsPrimitiveRoot.orderOf y).eq_pow_of_pow_eq_one j
  refine ⟨b,?_⟩
  rw [show 3*M*d=d*(3*M) by ring,pow_mul,←l,←pow_mul,←pow_mul,
    show b*(3*M)=M*b*3 by ring]

#print axioms ev_return
#print axioms stride_cube

end ThreeCubesResearch.VT
