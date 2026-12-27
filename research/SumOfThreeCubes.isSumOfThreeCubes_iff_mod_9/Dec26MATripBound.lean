import Dec26MATrip

/-! Integral output bounds for the tripling branch. The rational pair
can have unbounded denominators in the hypotheses. Only the initial
third coordinate and output coordinates must be integral. -/
namespace ThreeCubesResearch.NormPell.Trip

theorem clear {F : Type*} [CommRing F] [IsDomain F]
    {n a s w P D T g k S W : F}
    (hp : 4*P=s*(s^2+3*w^2)) (hd : D=denom n a s w) (nd : D≠0)
    (ht : D*T= -4*P*(a^3+n)*w^2) (hg : g=k*w)
    (hs : D*S=sumNum n s w) (hw : 3*a^3*D*W=diffNum n a s w) :
    3*n*k^2*T= -(a^3+n)*S*g^2 ∧ 3*a^3*P*(g-k*W)=(a^3-2*n)*g*T := by
  rw [hg]
  constructor
  · apply mul_left_cancel₀ nd
    unfold sumNum at hs
    linear_combination 3*n*k^2*ht+(a^3+n)*(k*w)^2*hs-3*n*(a^3+n)*(k*w)^2*hp
  · apply mul_left_cancel₀ nd
    unfold diffNum at hw
    unfold denom at hd
    linear_combination -P*k*hw-(a^3-2*n)*k*w*ht+3*a^3*P*k*w*hd

theorem divisibility {n a P T g k W : ℤ}
    (hp : P=n-a^3)
    (hw : 3*a^3*P*(g-k*W)=(a^3-2*n)*g*T) :
    ∃ J : ℤ, P*J=n*g*T ∧ a^3∣2*n*J := by
  let J := -g*T-3*a^3*(g-k*W)
  have je : P*J=n*g*T := by
    unfold J
    linear_combination -hw -g*T*hp
  refine ⟨J,je,J-3*n*(g-k*W),?_⟩
  unfold J
  linear_combination -hw+3*a^3*(g-k*W)*hp

theorem bound {n a P T g k S W : ℤ}
    (hp : P=n-a^3) (hn : 0<n) (ha : a^3+n<0)
    (ht : 0<T) (lt : T<P) (hc : IsCoprime g k) (gn : g≠0)
    (hs : 3*n*k^2*T= -(a^3+n)*S*g^2)
    (hw : 3*a^3*P*(g-k*W)=(a^3-2*n)*g*T) :
    -a^3 < 24*n^5 := by
  obtain ⟨J,je,jd⟩ := divisibility hp hw
  have pp : 0<P := lt_trans ht lt
  have gc : g^2∣3*n*T := by
    apply (show IsCoprime (g^2) (k^2) from hc.pow_left.pow_right).dvd_of_dvd_mul_right
    rw [show 3*n*T*k^2=3*n*k^2*T by ring,hs]
    exact dvd_mul_left _ _
  have gp : g^2≤3*n*T := Int.le_of_dvd (by positivity) gc
  have jn : J≠0 := by
    intro e
    rw [e,mul_zero] at je
    exact (mul_ne_zero (mul_ne_zero hn.ne' gn) ht.ne') je.symm
  have jl : |J|<n*|g| := by
    apply lt_of_mul_lt_mul_left _ pp.le
    have t := congrArg (fun x : ℤ => |x|) je
    simp only [abs_mul,abs_of_pos pp,abs_of_pos hn,abs_of_pos ht] at t
    rw [t,mul_comm P]
    exact mul_lt_mul_of_pos_left lt (by positivity)
  have av : -a^3 ≤ 2*n*|J| := by
    have h := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (by positivity : 2*n≠0) jn))
      ((dvd_abs _ _).mpr (neg_dvd.mpr jd))
    rwa [abs_mul,abs_of_pos (by positivity : 0<2*n)] at h
  have ag : -a^3<2*n*(n*|g|) := lt_of_le_of_lt av (mul_lt_mul_of_pos_left jl (by positivity))
  have e₁ := pow_lt_pow_left₀ ag (show 0 ≤ -a^3 by omega) (by decide : (2:ℕ)≠0)
  have e₂ : (-a^3)^2<12*n^5*T := by
    rw [show (2*n*(n*|g|))^2=4*n^4*g^2 by rw [mul_pow,mul_pow,mul_pow,sq_abs];ring] at e₁
    exact lt_of_lt_of_le e₁ (by
      rw [show 12*n^5*T=4*n^4*(3*n*T) by ring]
      exact mul_le_mul_of_nonneg_left gp (by positivity))
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ -a^3 by omega)
  rw [←pow_two]
  exact lt_trans e₂ (by
    rw [show 24*n^5*(-a^3)=12*n^5*(2*(-a^3)) by ring]
    exact mul_lt_mul_of_pos_left (by omega) (by positivity))

#print axioms clear
#print axioms divisibility
#print axioms bound

end ThreeCubesResearch.NormPell.Trip
