import Dec27IDOrbitTransfer

/-! The primitive split inputs have P-Q equal to a square
times a rational unit outside the primes dividing 6n. -/
namespace ThreeCubesResearch.ID.Orbit.Transfer

variable {n p q r h k s z l : ℤ}

private theorem primitive (hl : Prime l) (h2 : ¬l∣2)
    (hx : l∣p*q*(p+q)) (hy : l∣(p-q)^2*(p^2+p*q+q^2)) : l∣p := by
  have he : l∣4*p^6 := by
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := hy
    refine ⟨(p^3+2*p^2*q+2*p*q^2-3*q^3)*x+p*(4*p+3*q)*y,?_⟩
    linear_combination (p^3+2*p^2*q+2*p*q^2-3*q^3)*hx+p*(4*p+3*q)*hy
  have h4 : ¬l∣4 := by
    rw [show (4:ℤ)=2^2 by decide]
    exact fun d => h2 (hl.dvd_of_dvd_pow d)
  exact hl.dvd_of_dvd_pow ((hl.dvd_mul.mp he).resolve_left h4)

private theorem square_cancel {a b x y : ℤ}
    (hl : Prime l) (hx : ¬l∣x) (hy : ¬l∣y)
    (he : a^2*x=b^2*y) (j : ℕ) : l^j ∣ a ↔ l^j ∣ b := by
  rw [←Int.pow_dvd_pow_iff (n:=2) (a:=l^j) (b:=a) (by decide),
    ←Int.pow_dvd_pow_iff (n:=2) (a:=l^j) (b:=b) (by decide)]
  constructor
  · intro hd
    apply (hl.coprime_iff_not_dvd.mpr hy).pow_left.pow_left.dvd_of_dvd_mul_right
    rw [←he]
    exact dvd_mul_of_dvd_left hd x
  · intro hd
    apply (hl.coprime_iff_not_dvd.mpr hx).pow_left.pow_left.dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_of_dvd_left hd y

theorem support (hl : Prime l) (hn : ¬l∣6*n)
    (hp : ¬(l∣p ∧ l∣q ∧ l∣r ∧ l∣h))
    (hc : p*q*(p+q)-r^3=n*h^3)
    (hk : k=3*n*h^3+(p+q)*(p-q)^2)
    (hs : h*k*s=(p-q)^2*r^2)
    (hz : 3*h*k*z= -(p-q)^2*(p^2+p*q+q^2))
    (hne : h*k≠0)
    (hq : s ∣ n-z^3) (j : ℕ) : l^j ∣ p-q ↔ l^j ∣ h^2 := by
  have h2 : ¬l∣2 := fun d => hn (dvd_trans d ⟨3*n,by ring⟩)
  have h3 : ¬l∣3 := fun d => hn (dvd_trans d ⟨2*n,by ring⟩)
  have hn' : ¬l∣n := fun d => hn (dvd_mul_of_dvd_right d _)
  have cop : l∣s → ¬l∣z := by
    intro ds dz
    exact hn' (by simpa using dvd_add (dvd_trans ds hq) (dvd_pow dz (by decide : 3≠0)))
  by_cases dh : l∣h
  · have hr : ¬l∣r := by
      intro dr
      have hx : l∣p*q*(p+q) := by
        obtain ⟨u,hu⟩ := dh
        obtain ⟨v,hv⟩ := dr
        exact ⟨v*r^2+n*u*h^2,by linear_combination hc+r^2*hv+n*h^2*hu⟩
      have hy : l∣(p-q)^2*(p^2+p*q+q^2) := by
        obtain ⟨u,hu⟩ := dh
        exact ⟨-3*u*k*z,by linear_combination hz-3*k*z*hu⟩
      have hy' : l∣(q-p)^2*(q^2+q*p+p^2) := by
        convert hy using 1
        ring
      have hx' : l∣q*p*(q+p) := by simpa only [mul_comm q p,add_comm q p] using hx
      exact hp ⟨primitive hl h2 hx hy, primitive hl h2 hx' hy',dr,dh⟩
    have hu : ¬l∣s := by
      intro ds
      have he : s*(p^2+p*q+q^2)= -(3*z*r^2) := by
        apply mul_left_cancel₀ hne
        linear_combination (p^2+p*q+q^2)*hs+r^2*hz
      have hd := dvd_mul_of_dvd_left ds (p^2+p*q+q^2)
      rw [he,dvd_neg] at hd
      exact hr (hl.dvd_of_dvd_pow ((hl.dvd_mul.mp hd).resolve_left
        (fun d => cop ds ((hl.dvd_mul.mp d).resolve_left h3))))
    have hx : ¬l∣r^2-h*(p+q)*s := by
      intro d
      have hh := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dh (p+q)) s
      exact hr (hl.dvd_of_dvd_pow (show l∣r^2 by simpa using dvd_add d hh))
    have hy : ¬l∣3*n*s := fun d => hu ((hl.dvd_mul.mp d).resolve_left
      (fun t => hn' ((hl.dvd_mul.mp t).resolve_left h3)))
    exact square_cancel hl hx hy (by linear_combination -hs+h*s*hk) j
  have hd : ¬l∣p-q := by
    intro d
    have hk' : ¬l∣k := by
      intro dk
      have ht : l∣3*n*h^3 := by
        rw [hk] at dk
        simpa using dvd_sub dk (dvd_mul_of_dvd_right (dvd_pow d (by decide : 2≠0)) (p+q))
      exact dh (hl.dvd_of_dvd_pow ((hl.dvd_mul.mp ht).resolve_left
        (fun t => hn' ((hl.dvd_mul.mp t).resolve_left h3))))
    have ds : l∣s := by
      have ht : l∣h*k*s := by rw [hs]; exact dvd_mul_of_dvd_left (dvd_pow d (by decide : 2≠0)) _
      exact (hl.dvd_mul.mp ht).resolve_left (fun a => hk' ((hl.dvd_mul.mp a).resolve_left dh))
    apply cop ds
    have ht : l∣3*h*k*z := by
      rw [hz,neg_mul,dvd_neg]
      exact dvd_mul_of_dvd_left (dvd_pow d (by decide : 2≠0)) _
    exact (hl.dvd_mul.mp ht).resolve_left (fun a => hk' ((hl.dvd_mul.mp a).resolve_left
      (fun b => dh ((hl.dvd_mul.mp b).resolve_left h3))))
  by_cases hj : j=0
  · simp [hj]
  exact iff_of_false (fun d => hd (dvd_trans (dvd_pow_self l hj) d))
    (fun d => dh (hl.dvd_of_dvd_pow (dvd_trans (dvd_pow_self l hj) d)))

#print axioms support

end ThreeCubesResearch.ID.Orbit.Transfer
