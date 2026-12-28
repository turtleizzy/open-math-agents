import Dec28GRBracket

/-!
The rational orbit of the first point has no further integral points
unless M divides A*h^2. A primitive pair of integer coefficients records
this for arbitrary powers, including powers of two in the denominator.
-/

namespace ThreeCubesResearch.GRGap

variable {A h M R P g d e p m s t S W : ℤ} {k : ℕ}

structure Reduced (P M e p m : ℤ) : Prop where
  he : e≠0
  hp : P=e*p
  hm : M=e*m
  hc : IsCoprime m p
  hn : ¬ IsUnit m

theorem Data.reduced (a : Data A h M R P) (bad : ¬M∣A*h^2) :
    ∃ e p m, Reduced P M e p m := by
  let e := gcd P M
  let p := P/e
  let m := M/e
  have he : e≠0 := gcd_ne_zero_of_right a.hm
  have hp : P=e*p := (EuclideanDomain.mul_div_cancel' he (gcd_dvd_left P M)).symm
  have hm : M=e*m := (EuclideanDomain.mul_div_cancel' he (gcd_dvd_right P M)).symm
  have hc : IsCoprime p m := isCoprime_div_gcd_div_gcd a.hm
  refine ⟨e,p,m,he,hp,hm,hc.symm,?_⟩
  intro hu
  obtain ⟨z,hz⟩ : m∣p := hu.dvd
  have hmp : M∣P := ⟨z,by rw [hp,hm,hz];ring⟩
  apply bad
  rw [show A*h^2=P-2*M by linear_combination -a.hp]
  exact dvd_sub hmp (dvd_mul_left _ _)

structure Coeff (h e m s t : ℤ) (k : ℕ) : Prop where
  pair : ∃ S W : ℤ, s=(2*e)^k*S ∧ t=(2*e)^k*h*(2*W-S) ∧ IsCoprime m W

theorem Reduced.next (r : Reduced P M e p m) (a : Data A h M R P)
    (h₀ : Coeff h e m s t k) :
    Coeff h e m (P*s+A*h*t) (P*t+R*h*s) (k+1) ∧
      P*s+A*h*t≠g*(2*|M|)^(k+1) := by
  obtain ⟨S,W,hs,ht,hw⟩ := h₀.pair
  let u := p*W+m*(S-2*W)
  let v := p*W+m*(S-W)
  have hu : IsCoprime m u := (r.hc.mul_right hw).add_mul_left_right _
  have hv : IsCoprime m v := (r.hc.mul_right hw).add_mul_left_right _
  have hp : A*h^2=e*p-2*(e*m) := by rw [←r.hp,←r.hm,a.hp];ring
  have hr : R=e*p+2*(e*m) := by rw [←r.hp,←r.hm,a.hp,a.hr];ring
  have h₁ : P*s+A*h*t=(2*e)^(k+1)*u := by
    unfold u
    rw [hs,ht,r.hp,pow_succ]
    linear_combination (2*e)^k*(2*W-S)*hp
  have h₂ : P*t+R*h*s=(2*e)^(k+1)*h*(2*v-u) := by
    unfold u v
    rw [hs,ht,r.hp,hr,pow_succ]
    ring
  refine ⟨⟨⟨u,v,h₁,h₂,hv⟩⟩,?_⟩
  intro heq
  obtain ⟨b,hb⟩ : ∃ b : ℤ, 2*|M|=(2*e)*(m*b) := by
    rcases abs_choice M with h|h
    · exact ⟨1,by rw [h,r.hm];ring⟩
    · exact ⟨-1,by rw [h,r.hm];ring⟩
  rw [h₁,hb,mul_pow (2*e)] at heq
  have h₃ : u=g*(m*b)^(k+1) := by
    apply mul_left_cancel₀ (pow_ne_zero (k+1) (mul_ne_zero (by decide : (2:ℤ)≠0) r.he))
    linear_combination heq
  apply r.hn
  apply hu.isUnit_of_dvd
  exact ⟨g*b*(m*b)^k,by rw [h₃,pow_succ];ring⟩

def scale (M : ℤ) (k : ℕ) := (2*|M|)^k

theorem Data.gap_aux (a : Data A h M R P) (r : Reduced P M e p m)
    (c : On A R M 1 g d) (hg : 1<g) (k : ℕ)
    (bound : ∀ i : ℕ, i<k → 16*M^2*scale M i^2≤A) :
    ∃ s t : ℤ, On A R M (scale M k) s t ∧ Coeff h e m s t k ∧
      P^k≤ s ∧ s<g*scale M k := by
  induction k with
  | zero =>
    refine ⟨1,h,by simpa [scale] using a.first,⟨⟨1,1,?_,?_,?_⟩⟩,by simp,?_⟩
    · ring
    · ring
    · exact isCoprime_one_right
    · simpa [scale] using hg
  | succ k ih =>
    obtain ⟨s,t,h₀,h₁,h₂,h₃⟩ := ih (fun i hi => bound i (by omega))
    obtain ⟨h₄,h₅⟩ := r.next (g:=g) a h₁
    have u : scale M (k+1)=2*|M| *scale M k := pow_succ' _ _
    refine ⟨P*s+A*h*t,P*t+R*h*s,?_,h₄,?_,?_⟩
    · rw [u];exact a.step h₀
    · rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left h₂ a.sizes.2.1.le).trans
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg a.ha.le a.hh.le) h₀.ht))
    · exact lt_of_le_of_ne (by rw [u];exact a.bracket h₀ c (bound k (by omega)) h₃) h₅

theorem Data.gap (a : Data A h M R P) (bad : ¬M∣A*h^2)
    (c : On A R M 1 g d) (hg : 1<g) (k : ℕ)
    (bound : 16*M^2*scale M k^2≤A) :
    P^k<g*scale M k := by
  obtain ⟨e,p,m,r⟩ := a.reduced bad
  have t : ∀ i : ℕ, i<k → 16*M^2*scale M i^2≤A := by
    intro i hi
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) bound
    have hb := abs_pos.mpr a.hm
    unfold scale
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by omega) hi.le) 2
  obtain ⟨s,u,_,_,h₀,h₁⟩ := a.gap_aux r c hg k t
  exact h₀.trans_lt h₁

#print axioms Data.reduced
#print axioms Reduced.next
#print axioms Data.gap

end ThreeCubesResearch.GRGap
