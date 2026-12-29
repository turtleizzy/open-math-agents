import Dec29ICNFib

/-! An explicit lifting argument for the coefficient at a chosen prime. -/
namespace ThreeCubesResearch.ICN

structure Rise (r A : ℕ) (f : ℕ → ℤ) : Prop where
  prime : r.Prime
  step : ∀ t i : ℕ, ∃ c : ℤ, ¬ (r:ℤ)∣c ∧ ∀ u : ℕ, ∃ j : ℤ,
    f (t+r^i*u)-f t=(r:ℤ)^(A+i)*(u*c+r*j)

def highCoef (p : ℤ) (L t : ℕ) : ℤ := p^expN (2+L*t)

variable {r A L a b : ℕ} {w : Gold} {p y f0 : ℤ} {f : ℕ → ℤ}

theorem Fibre.rise (v : Fibre r L a w) (hb : 2≤b)
    (e : p^(r*(r-1))=1+(r:ℤ)^b*y) (py : ¬(r:ℤ)∣p*y) :
    Rise r (a+b) (highCoef p L) := by
  refine ⟨v.prime,?_⟩
  intro t i
  let g := (tau^2*w).re
  let F := p^expN (2+L*t)
  have prime : Prime (r:ℤ) := Nat.prime_iff_prime_int.mp v.prime
  have p0 : ¬ (r:ℤ)∣p := fun h => py (dvd_mul_of_dvd_left h _)
  have y0 : ¬ (r:ℤ)∣y := fun h => py (dvd_mul_of_dvd_right h _)
  have f0 : ¬ (r:ℤ)∣F := fun h => p0 (prime.dvd_of_dvd_pow h)
  refine ⟨-(F*y*g),?_,?_⟩
  · rw [dvd_neg]
    intro d
    exact ((prime.dvd_or_dvd ((prime.dvd_or_dvd d).resolve_right v.derivative)).resolve_left f0)
      |> y0
  intro u
  obtain ⟨j,hj,k,hk⟩ := v.step i t u
  obtain ⟨z,hz⟩ := linear_step r b hb y (a+i) j
  refine ⟨F*(k*y+z),?_⟩
  unfold highCoef
  rw [hj,pow_add p,show r^(a+i)*(r*(r-1))*j=r*(r-1)*(r^(a+i)*j) by ring,
    pow_mul p,e,hz,show b+(a+i)=a+b+i by omega]
  unfold F g
  linear_combination (p^expN (2+L*t)*(r:ℤ)^(a+b+i)*y)*hk

theorem Rise.shift (v : Rise r A f) (i t u : ℕ) :
    (r:ℤ)^(A+i)∣f (t+r^i*u)-f t := by
  obtain ⟨c,_,h⟩ := v.step t i
  obtain ⟨j,hj⟩ := h u
  exact ⟨u*c+r*j,hj⟩

theorem next_digit (rp : r.Prime) {C : ℕ} (cop : ¬r∣C)
    {c : ℤ} (ec : ¬(r:ℤ)∣c) (d : ℤ) :
    ∃ u : ℕ, (r:ℤ)∣d+C*(u:ℤ)*c := by
  have : Fact r.Prime := ⟨rp⟩
  have c0 : (c:ZMod r)≠0 := fun e => ec ((ZMod.intCast_zmod_eq_zero_iff_dvd c r).mp e)
  have C0 : (C:ZMod r)≠0 := fun e => cop ((ZMod.natCast_eq_zero_iff C r).mp e)
  refine ⟨(-d/((C:ZMod r)*c)).val,(ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  field_simp
  ring

theorem Rise.lift (v : Rise r A f) (h : (r:ℤ)^A∣f 0+f0)
    (i t C : ℕ) (cop : ¬r∣C) :
    ∃ d : ℕ, (r:ℤ)^(A+i)∣f (t+C*d)+f0 := by
  induction i with
  | zero =>
    have g := v.shift 0 0 t
    simp only [pow_zero,one_mul,zero_add,add_zero] at g
    refine ⟨0,?_⟩
    rw [mul_zero,add_zero,add_zero,show f t+f0=f t-f 0+(f 0+f0) by ring]
    exact dvd_add g h
  | succ i ih =>
    obtain ⟨d,e⟩ := ih
    obtain ⟨q,hq⟩ := e
    obtain ⟨c,ec,w⟩ := v.step (t+C*d) i
    obtain ⟨u,v',hv⟩ := next_digit v.prime cop ec q
    obtain ⟨j,hj⟩ := w (C*u)
    refine ⟨d+r^i*u,v'+j,?_⟩
    rw [show t+C*(d+r^i*u)=t+C*d+r^i*(C*u) by ring,
      show A+i.succ=A+i+1 by omega,pow_succ]
    push_cast at hj
    linear_combination hq+hj+(r:ℤ)^(A+i)*hv

#print axioms Fibre.rise
#print axioms Rise.lift
end ThreeCubesResearch.ICN
