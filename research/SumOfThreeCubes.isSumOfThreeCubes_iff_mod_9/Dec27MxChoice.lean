import Dec27MxInert

/-! Two primes with a common patch at the modulus, the first prescribing
the residue at the second step. -/
namespace ThreeCubesResearch.GUCone.Approx

variable {m p q a b c u v n : ℤ}

theorem Inert.nonunit (hp : Inert p) : ¬IsUnit p := by
  rw [Int.isUnit_iff]
  have := hp.prime.two_le
  omega

theorem unit_res (ha : IsCoprime m a) (hu : IsCoprime m u) :
    ∃ x : ℤ, IsCoprime m x ∧ a*x ≡ u [ZMOD m] := by
  obtain ⟨i,hi⟩ := inverse_mod ha
  have hc : IsCoprime m (a*i) := coprime_mod hi ⟨0,1,by ring⟩
  exact ⟨i*u,hc.of_mul_right_right.mul_right hu,
    by rw [←mul_assoc];simpa only [one_mul] using hi.mul_right u⟩

theorem root_unit (h : IsCoprime m n) (e : a^3 ≡ n [ZMOD m]) :
    IsCoprime m a := by
  have : IsCoprime m (a^3) := coprime_mod e h
  rw [pow_succ] at this
  exact this.of_mul_right_right

structure Choice (m n b c u v B p q w : ℤ) : Prop where
  primeP : Inert p
  primeQ : Inert q
  sizeP : B < |p|
  sizeQ : B < |q|
  mp : IsCoprime m p
  mq : IsCoprime m q
  pq : IsCoprime p q
  cubic : w^3 ≡ n [ZMOD p]
  wp : IsCoprime p w
  nq : IsCoprime q (n+3*(b*p))
  uvP : p ≡ u [ZMOD m]
  uvQ : q ≡ v [ZMOD m]
  direction : c*q ≡ -2*w^2 [ZMOD p]

theorem choose (hm : m≠0) (h3 : 3∣m) (hn : n≠0) (b : ℤ) (hc : c≠0)
    (hu : IsCoprime m u) (hv : IsCoprime m v) (B : ℤ) :
    ∃ p q w, Choice m n b c u v B p q w := by
  obtain ⟨p,hp,lb,ep⟩ := signed_prime hm h3 hu (|B|+|n|+|c|+3)
  have hB := abs_nonneg B
  have ha := abs_nonneg n
  have hd := abs_nonneg c
  have h1 := le_abs_self B
  rw [abs_of_nonneg (by omega)] at lb
  have cp := coprime_mod ep hu
  have cn := hp.coprime hn (by omega)
  have nc : n+3*(b*p)≠0 := by
    intro he
    exact hp.nonunit (cn.isUnit_of_dvd ⟨-3*b,by linear_combination he⟩)
  obtain ⟨w,hw⟩ := hp.cube n
  have cw := root_unit cn hw
  have c2 : IsCoprime p (-2) := hp.coprime (by decide) (by norm_num;omega)
  obtain ⟨t,ct,et⟩ := unit_res (hp.coprime hc (by omega)) (c2.mul_right (cw.pow_right (n:=2)))
  obtain ⟨y,ey,fy⟩ := crt cp v t
  have cy := (coprime_mod ey hv).mul_left (coprime_mod fy ct)
  obtain ⟨q,hq,lbq,eq⟩ := signed_prime (mul_ne_zero hm hp.ne)
    (dvd_mul_of_dvd_left h3 p) cy (|B|+|n+3*(b*p)|+1)
  have := abs_nonneg (n+3*(b*p))
  rw [abs_of_nonneg (by omega)] at lbq
  have cq := coprime_mod eq cy
  exact ⟨p,q,w,hp,hq,by omega,by omega,cp,cq.of_mul_left_left,cq.of_mul_left_right,
    hw,cw,hq.coprime nc (by omega),ep,(eq.of_dvd (dvd_mul_right _ _)).trans ey,
    (((eq.of_dvd (dvd_mul_left _ _)).trans fy).mul_left c).trans et⟩

#print axioms choose
end ThreeCubesResearch.GUCone.Approx
