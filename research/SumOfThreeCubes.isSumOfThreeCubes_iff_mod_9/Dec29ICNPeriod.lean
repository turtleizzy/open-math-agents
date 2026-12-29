import Dec29ICNRise

/-! Periods and nonvanishing coefficients for the arithmetic progressions of depths. -/
namespace ThreeCubesResearch.ICN
open QuadraticAlgebra

def ride (n : ℕ) : Equiv.Perm (ZMod n × ZMod n) where
  toFun v := (v.1+v.2,v.1+2*v.2)
  invFun v := (2*v.1-v.2,v.2-v.1)
  left_inv := by rintro ⟨a,b⟩;simp;constructor <;> ring
  right_inv := by rintro ⟨a,b⟩;simp;constructor <;> ring

theorem ride_eq (n j : ℕ) :
    (ride n ^ j) (1,0) = ((expN j:ZMod n),(expH j:ZMod n)) := by
  induction j with
  | zero =>
    rw [pow_zero,Equiv.Perm.one_apply,show expN 0=1 by decide,show expH 0=0 by decide]
    simp
  | succ j ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,(exponent_step j).1,(exponent_step j).2]
    push_cast
    rfl

theorem ride_period (n : ℕ) (hn : 0 < n) :
    ∃ D : ℕ, 0<D ∧ ∀ L : ℕ, D∣L →
      ((n:ℤ)∣(tau^L).re-1 ∧ (n:ℤ)∣(tau^L).im) ∧
       ∀ j, expN (2+L*j) ≡ 2 [MOD n] := by
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨orderOf (ride n),orderOf_pos _,?_⟩
  intro L h
  have i : ride n ^ L = 1 := orderOf_dvd_iff_pow_eq_one.mp h
  have v := ride_eq n L
  rw [i,Equiv.Perm.one_apply,Prod.mk.injEq] at v
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
    rw [←cast_expN]
    push_cast
    rw [←v.1,sub_self]
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
    rw [←cast_expH]
    push_cast
    exact v.2.symm
  intro j
  have k := ride_eq n (2+L*j)
  rw [pow_add,pow_mul,i,one_pow,mul_one,ride_eq,Prod.mk.injEq] at k
  have w := (ZMod.natCast_eq_natCast_iff _ _ n).mp k.1.symm
  rw [show expN 2=2 by decide] at w
  exact w

theorem split_common (r : ℕ) (hr : 1<r) (x y : ℤ) (hy : y≠0) :
    ∃ a : ℕ, ∃ u v : ℤ, x=(r:ℤ)^a*u ∧ y=(r:ℤ)^a*v ∧ ¬ ((r:ℤ)∣u ∧ (r:ℤ)∣v) := by
  by_cases h : (r:ℤ)∣x ∧ (r:ℤ)∣y
  · obtain ⟨j,hj⟩ := h.1
    obtain ⟨k,hk⟩ := h.2
    have k0 : k≠0 := fun e => hy (by rw [hk,e,mul_zero])
    obtain ⟨a,u,v,f,g,e⟩ := split_common r hr j k k0
    refine ⟨a+1,u,v,?_,?_,e⟩
    · rw [hj,f,pow_succ',mul_assoc]
    rw [hk,g,pow_succ',mul_assoc]
  exact ⟨0,x,y,by simp,by simp,h⟩
termination_by y.natAbs
decreasing_by
  rw [hk,Int.natAbs_mul,Int.natAbs_natCast]
  exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr k0) hr

variable {r L : ℕ} {p : ℤ}

theorem make_fibre (h : r.Prime) (b : 3 < r) :
    ∃ D : ℕ, 0<D ∧ ∀ L : ℕ, 0<L → D∣L → ∃ a w, Fibre r L a w := by
  obtain ⟨U,u,f⟩ := ride_period (r^2) (by positivity)
  obtain ⟨V,v,g⟩ := ride_period (r-1) (by omega)
  refine ⟨U*V,by positivity,?_⟩
  intro L l d
  have j := (f L (dvd_trans (dvd_mul_right _ _) d)).1
  push_cast at j
  obtain ⟨x,hx⟩ := j.1
  obtain ⟨y,hy⟩ := j.2
  have y0 : y≠0 := by
    intro e
    have := tau_growth L
    rw [e,mul_zero] at hy
    omega
  obtain ⟨a,u',v',f',g',e⟩ := split_common r (by omega) x y y0
  refine ⟨a+1,⟨u',v'⟩,h,b,by omega,?_,e,
    (g L (dvd_trans (dvd_mul_left _ _) d)).2⟩
  ext
  · rw [re_add,re_one,scalar_mul_re,show a+1+1=2+a by omega,pow_add]
    change _=1+(_:_)*u'
    rw [f'] at hx
    linear_combination hx
  rw [im_add,im_one,scalar_mul_im,show a+1+1=2+a by omega,pow_add]
  change _=0+(_:_)*v'
  rw [g'] at hy
  linear_combination hy

theorem make_base (hr : r.Prime) (big : 3 < r) (hp : 2≤p) (cp : ¬(r:ℤ)∣p) :
    ∃ b : ℕ, ∃ y : ℤ, 2≤b ∧ p^(r*(r-1))=1+(r:ℤ)^b*y ∧ ¬(r:ℤ)∣p*y := by
  have : Fact r.Prime := ⟨hr⟩
  have p0 : (p:ZMod r)≠0 := fun e => cp ((ZMod.intCast_zmod_eq_zero_iff_dvd p r).mp e)
  have d : (r:ℤ)∣p^(r-1)-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one p0,sub_self]
  obtain ⟨t,ht⟩ := d
  obtain ⟨z,hz⟩ := binomial_two t (r:ℤ) r
  have e : p^(r*(r-1))=1+(r:ℤ)^2*(t+z) := by
    rw [mul_comm r (r-1),pow_mul,show p^(r-1)=1+r*t by linarith,hz]
    ring
  have t0 : t+z≠0 := by
    intro j
    have w := one_lt_pow₀ (show 1<p by omega) (show r*(r-1)≠0 by exact mul_ne_zero (by omega) (by omega))
    rw [j,mul_zero,add_zero] at e
    omega
  obtain ⟨i,u,v,_,k,g⟩ := split_common r (by omega) 0 (t+z) t0
  have z0 : u=0 := (mul_eq_zero.mp (show (r:ℤ)^i*u=0 from ‹0=(r:ℤ)^i*u›.symm)).resolve_left
    (by positivity)
  refine ⟨2+i,v,by omega,by rw [e,k,pow_add,mul_assoc],?_⟩
  intro j
  exact g ⟨by rw [z0];simp,((Nat.prime_iff_prime_int.mp hr).dvd_or_dvd j).resolve_left cp⟩

theorem has_rise (hr : r.Prime) (big : 3 < r) (hp : 2≤p) (cp : ¬(r:ℤ)∣p) :
    ∃ D : ℕ, 0<D ∧ ∀ L : ℕ, 0<L → D∣L → ∃ A, Rise r A (highCoef p L) := by
  obtain ⟨D,d,g⟩ := make_fibre hr big
  obtain ⟨b,y,h,e,t⟩ := make_base hr big hp cp
  refine ⟨D,d,?_⟩
  intro L l j
  obtain ⟨a,w,v⟩ := g L l j
  exact ⟨a+b,v.rise h e t⟩

#print axioms ride_period
#print axioms has_rise
end ThreeCubesResearch.ICN
