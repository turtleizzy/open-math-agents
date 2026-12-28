import Dec27IDSecantPrimitive

/-! At prescribed coprime denominators there are unbounded hard levels
on a single pair sum admitting a prime-gap secant and a primitive
integral output. -/
namespace ThreeCubesResearch.ID.Secant

variable {a c d V s n : ℤ}

structure Family (a c d V n : ℤ) : Prop where
  hard : n%9=3
  coprime : IsCoprime d n
  points : ∃ A B C D : ℤ, 4*A^3-d*B^2=27*a^6*(4*n+d^3) ∧
    4*C^3-3*d*D^2=c^6*(4*n+d^3) ∧ A*c^2-3*C*a^2= -2 ∧
    IsCoprime A (3*a^2) ∧ IsCoprime C (c^2) ∧ V=3*a^2*C
  primitive : ∃ x y z : ℤ, x^3+y^3+z^3=n ∧ x+y= -d ∧
    ∀ g : ℤ, g∣x → g∣y → g∣z → g∣1
  level : ∃ s : ℤ, d*s=3*V^2-6*V+4 ∧
    4*V^3-d*(s+2)^2=27*(a*c)^6*(4*n+d^3)

theorem produce (ht : a*c≠0) (ha : ¬3∣a) (hc : IsCoprime (3*a) c)
    (ho : Odd (a*c)) (hd : Chosen a c d) (h : Aligned a c d V) :
    ∃ n : ℤ, Family a c d V n := by
  obtain ⟨s,A,B,C,D,hp⟩ := parameters ha hd h
  obtain ⟨n,hn,h₁,h₂⟩ := hp.level hd hc (odd_factor ho) ht
  obtain ⟨hA,hC⟩ := hp.reduced ho
  refine ⟨n,hn,hp.coprime hd.odd h₂,⟨A,B,C,D,h₁,h₂,hp.gap,hA,hC,hp.second⟩,
    hp.output hd hc ho ht h₁ h₂,s,hp.norm,?_⟩
  rw [hp.second,hp.minus]
  linear_combination 27*a^6*h₂

theorem levels (ht : a*c≠0) (ha : ¬3∣a) (hc : IsCoprime (3*a) c)
    (ho : Odd (a*c)) (L : ℤ) :
    ∃ (p : ℕ) (V : ℤ), p.Prime ∧ L<p ∧ Chosen a c p ∧
      ∀ t : ℤ, ∃ n : ℤ, Family a c p (V+18*(a*c)^3*p*t) n := by
  obtain ⟨p,pp,hp,hd⟩ := select ht hc ho L
  obtain ⟨V,hV⟩ := progression hc ho pp hd
  exact ⟨p,V,pp,hp,hd,fun t => produce ht ha hc ho hd (hV t)⟩

theorem lower (h : Family a c d V n) (hd : 0<d) (hv : V<0) :
    27*(a*c)^6*n ≤ V := by
  obtain ⟨s,-,he⟩ := h.level
  have h₁ : V^3≤V := by
    have h' : 1≤V^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonpos_left h' hv.le]
  have h₂ : 0≤d*(s+2)^2 := by positivity
  have h₃ : 0≤27*(a*c)^6*d^3 := by positivity
  linarith only [he,h₁,h₂,h₃]

theorem below (V M : ℤ) (h : d≠0) : ∃ t : ℤ, V+d*t < M := by
  by_cases h₀ : V<M
  · exact ⟨0,by simpa using h₀⟩
  have h₁ : 1≤d^2 := by
    have : 0<d^2 := sq_pos_of_ne_zero h
    omega
  refine ⟨d*(M-V-1),?_⟩
  nlinarith [mul_le_mul_of_nonpos_right h₁ (show M-V-1≤0 by omega)]

theorem prescribed (ht : a*c≠0) (ha : ¬3∣a) (hc : IsCoprime (3*a) c)
    (ho : Odd (a*c)) (L : ℤ) :
    ∃ p : ℕ, p.Prime ∧ L<p ∧ ∀ M : ℤ, ∃ V n : ℤ, n<M ∧ Family a c p V n := by
  obtain ⟨p,V,pp,hp,-,hs⟩ := levels ht ha hc ho L
  have hd : (0:ℤ)<p := by exact_mod_cast pp.pos
  refine ⟨p,pp,hp,fun M => ?_⟩
  have hpos : 0<27*(a*c)^6 := by positivity
  have hne : 18*(a*c)^3*(p:ℤ)≠0 := mul_ne_zero
    (mul_ne_zero (by decide) (pow_ne_zero _ ht)) hd.ne'
  obtain ⟨t,hh⟩ := below V (min 0 (27*(a*c)^6*M)) hne
  obtain ⟨n,hn⟩ := hs t
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh
  exact ⟨_,n,lt_of_mul_lt_mul_left (lt_of_le_of_lt (lower hn hd h₁) h₂) hpos.le,hn⟩

#print axioms levels
#print axioms prescribed

end ThreeCubesResearch.ID.Secant
