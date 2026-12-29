import Dec29ICNScale

/-! One step of the forward recurrence for the congruence matrices. -/
namespace ThreeCubesResearch.ICN
variable {I : Type*} [Fintype I] [DecidableEq I]
  {m : ℕ} {w : I → ZMod m} {k B a b u h d : ℤ} {p q r : ℕ}

structure Box (k B : ℤ) (w : I → ZMod m) (p q r : ℕ) (a b u h d : ℤ) : Prop where
  pp : 1 ≤ p
  pq : p ≤ q
  qr : q ≤ r
  rq : (r:ℝ) ≤ (rho-1)*q
  hc : |h| ≤ k^(r-q)
  dc : |d| ≤ k^q
  ta : Scale k B w p a
  tb : Scale k B w q b
  tu : Scale k B w r u

theorem Box.next (x : Box k B w p q r a b u h d) (e : Bases I k B) :
    Box k B w q (q+r) (q+r+r) b (b*u-h*a^2)
      ((b*u-h*a^2)*u - h*a*b^2) (h*d) (h*d^2) := by
  have pp := x.pp
  have pq := x.pq
  have qr := x.qr
  have hk : 0 ≤ k := by linarith [e.one]
  have t := x.tb.exchange x.tu x.ta x.ta e (by omega) (by omega) pp pp
    (by omega) (x.hc.trans <| pow_le_pow_right₀ e.one (by omega))
  rw [←sq] at t
  refine ⟨by omega,by omega,by omega,?_,?_,?_,x.tb,t,?_⟩
  · push_cast
    have g := mul_le_mul_of_nonneg_left x.rq (sub_nonneg.mpr rho_bounds.2.le)
    have z := congrArg (fun y => y*(q:ℝ)) rho_eq
    linarith
  · rw [abs_mul]
    have hd := mul_le_mul x.hc x.dc (abs_nonneg _) (pow_nonneg hk _)
    simpa only [←pow_add,Nat.sub_add_cancel qr,Nat.add_sub_cancel_left] using hd
  · rw [abs_mul,abs_pow]
    have hd := mul_le_mul x.hc (pow_le_pow_left₀ (abs_nonneg _) x.dc 2)
      (sq_nonneg _) (pow_nonneg hk _)
    rwa [←pow_mul,←pow_add,show r-q+q*2=q+r by omega] at hd
  have v := x.tb.mul x.tb e (by omega) (by omega)
  have l := t.exchange x.tu x.ta v e (by omega) (by omega) pp (by omega)
    (by omega) (x.hc.trans <| pow_le_pow_right₀ e.one (by omega))
  rwa [←sq,←mul_assoc h] at l

theorem Box.init (hd : |d| ≤ k^2)
    (x : Scale k B w 2 a) (y : Scale k B w 2 b) (z : Scale k B w 2 u) :
    Box k B w 2 2 2 a b u 1 d :=
  ⟨by decide,le_rfl,le_rfl,by norm_num; linarith [rho_bounds.1],by simp,hd,x,y,z⟩

#print axioms Box.next
end ThreeCubesResearch.ICN
