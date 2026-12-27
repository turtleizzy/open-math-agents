import Dec26GUNearQuad

/-! Explicit bounds at the two neighboring arguments in a change of sign. -/
namespace ThreeCubesResearch.GUNear

def gain (f : Quad) (C : ℤ) := (f.err+1)^6*C^5

theorem gain_pos (f : Quad) {C : ℤ} (hc : 0<C) : 0<gain f C := by
  have := f.err_pos
  unfold gain
  positivity

variable {f g : Quad} {C H K t i : ℤ}

structure Close (C G H i s R : ℤ) : Prop where
  large : H≤R
  cap : C≤R
  small : 100*R≤ s
  neg : i= -4*H → 4*R^3-C*s< -4*H
  pos : i=4*H → 4*H≤4*R^3-C*s
  power : ∀ m : ℤ, 4*m=4*R^3-C*s → m^6≤G*s^5

private theorem power {m s R : ℤ} (f : Quad) (h : t^6≤C*s)
    (e : |4*R^3-C*s|≤4*((f.err+1)*t^5)) (he : 4*m=4*R^3-C*s) :
    m^6≤gain f C*s^5 := by
  rw [←he,abs_mul,abs_of_pos (by decide : (0:ℤ)<4)] at e
  have hm : |m|≤(f.err+1)*t^5 := by omega
  have hp := pow_le_pow_left₀ (abs_nonneg m) hm 6
  have h₆ : |m|^6=m^6 := by
    rw [show (6:ℕ)=2*3 by decide,pow_mul,sq_abs,←pow_mul]
  rw [h₆] at hp
  have h₅ := pow_le_pow_left₀ (show 0≤t^6 by positivity) h 5
  apply hp.trans
  unfold gain
  linear_combination (f.err+1)^6*h₅

private theorem floor (hc : 0<C) (ht : 200*C≤t) (hv : 2*f.val t^3≤C*g.val t) :
    400*f.val t≤g.val t ∧ t^6≤C*g.val t := by
  have tt : 1≤t := by omega
  have hf := f.lower tt
  have hl : t≤f.val t := le_trans (by nlinarith : t≤t^2) hf
  have hh := pow_le_pow_left₀ (sq_nonneg _) hf 3
  have hp : 200*C≤f.val t^2 := by nlinarith
  constructor
  · apply le_of_mul_le_mul_left _ hc
    nlinarith [mul_le_mul_of_nonneg_right hp (show 0≤f.val t by omega)]
  have hp0 : 0≤f.val t := by omega
  nlinarith [show 0≤f.val t^3 by positivity]

theorem close (hc : 0<C) (hh : 0<H) (hk : 200*C+H≤K)
    (hi : i= -4*H ∨ i=4*H) (h0 : 4*f.val K^3-C*g.val K< i) :
    ∃ t : ℤ, K≤t ∧ Close C (gain f C) H i (g.val t) (f.val t) := by
  obtain ⟨t,ht,lo,up⟩ := cross hc (by omega) h0
  have tt : 1≤t := by omega
  have hl : t≤f.val t := le_trans (by nlinarith : t≤t^2) (f.lower tt)
  have hv : 2*f.val t^3≤C*g.val t := by
    have h₂ : 2≤f.val t := by omega
    have h₃ : 2*f.val t≤f.val t^3 := by nlinarith [show 2≤f.val t^2 by nlinarith]
    omega
  obtain ⟨small,pow⟩ := floor hc (by omega) hv
  have e₅ : H≤t^5 := by
    have hp := pow_le_pow_right₀ tt (by decide : 1≤ (5:ℕ))
    rw [pow_one] at hp
    omega
  have j := f.jump tt
  have mon := g.mono tt
  have hmon := mul_le_mul_of_nonneg_left mon hc.le
  rcases hi with h|h
  · refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_⟩⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    intro m he
    apply power f pow _ he
    rw [add_mul,one_mul,abs_le]
    omega
  refine ⟨t+1,by omega,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · have := f.mono tt
    omega
  · have := f.mono tt
    omega
  · have := f.next tt
    omega
  · omega
  · omega
  intro m he
  apply power f (pow.trans hmon) _ he
  rw [add_mul,one_mul,abs_le]
  omega

#print axioms close
end ThreeCubesResearch.GUNear
