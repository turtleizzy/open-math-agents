import FixedThirdFamily

/-! The genus-two quotient attached to the fixed-third-coordinate
parametrization and the nonintegral j-invariants of its elliptic quotients. -/

namespace ThreeCubesResearch.FixedThirdElliptic

theorem norm_factors {p e f : ℤ} (h : 12*e*f=p^6-1) (a b : ℤ) :
    ((p^3+1)^2*b^2+12*e^2*a^2)*((p^3-1)^2*b^2+12*e^2*a^2)=
    48*e^2*((a*b)^2+3*(e*a^2+f*b^2)^2) := by
  linear_combination -b^2*((p^6-1+12*e*f)*b^2+24*e^2*a^2)*h

theorem genus_two {K : Type*} [Field K] [CharZero K] {p e f t s : K}
    (h : 12*e*f=p^6-1) (t0 : t≠0) (c : 4*s^3=t^3+3*t*(e*t^2+f)^2) :
    (3*(e^2*t^2-f^2/t^2))^2=(4*(s/t)^3-1)*(4*(s/t)^3-p^6) := by
  have C : 4*(s/t)^3=3*e^2*t^2+(6*e*f+1)+3*f^2/t^2 := by
    field_simp;linear_combination c
  rw [C,show p^6=12*e*f+1 by linear_combination -h]
  field_simp
  ring

theorem quotient {K : Type*} [Field K] {x y c : K} (hx : x≠0)
    (h : y^2=x^6-c*x^3+1) :
    (y*(x+1)/x^2)^2=((x+1/x)^3-3*(x+1/x)-c)*(x+1/x+2) := by
  field_simp
  linear_combination (x+1)^2*h

/-- The two choices of sign give the curves with parameters c and -c. -/
theorem j_identity {K : Type*} [Field K] [CharZero K] (u : K) (hu : u≠0) :
    let c := u+1/u
    (144*(5-2*c))^3*((u-1)^2*(u+1)^6)=
      6912*u*(u-2)^3*(2*u-1)^3*(-432*(c-2)*(c+2)^3) := by
  dsimp;field_simp;ring

theorem cyclotomic_prime (p : ℕ) (hp : 2≤p) :
    ∃ q : ℕ, q.Prime ∧ 3<q ∧ q∣p^2+p+1 := by
  let N := p^2+p+1
  have big : 3<N := by dsimp [N];nlinarith
  have inc : ¬9∣N := by
    intro dv
    have zero := (ZMod.natCast_eq_zero_iff N 9).2 dv
    have bad : ∀ t : ZMod 9, t^2+t+1≠0 := by decide +kernel
    exact bad p (by simpa [N] using zero)
  have odd : ¬2∣N := by
    intro dv
    have zero := (ZMod.natCast_eq_zero_iff N 2).2 dv
    have bad : ∀ t : ZMod 2, t^2+t+1≠0 := by decide +kernel
    exact bad p (by simpa [N] using zero)
  by_cases h : 3∣N
  · obtain ⟨k,E⟩ := h
    have k1 : k≠1 := by omega
    obtain ⟨q,prime,qk⟩ := Nat.exists_prime_and_dvd k1
    have qN : q∣N := E ▸ dvd_mul_of_dvd_right qk 3
    have q2 : q≠2 := fun eq => odd (eq ▸ qN)
    have q3 : q≠3 := by rintro rfl;omega
    exact ⟨q,prime,by have := prime.two_le;omega,qN⟩
  · obtain ⟨q,prime,div⟩ := Nat.exists_prime_and_dvd (by omega : N≠1)
    have q2 : q≠2 := fun eq => odd (eq ▸ div)
    have q3 : q≠3 := fun eq => h (eq ▸ div)
    exact ⟨q,prime,by have := prime.two_le;omega,div⟩

theorem j_not_integer {p : ℕ} (hp : 2≤p) {s : ℤ} (sign : s=1 ∨ s= -1) (j : ℤ) :
    let u := s*(p:ℤ)^3
    j*(u-1)^2*(u+1)^6≠6912*u*(u-2)^3*(2*u-1)^3 := by
  obtain ⟨q,hq,big,div⟩ := cyclotomic_prime p hp
  let : Fact q.Prime := ⟨hq⟩
  have z := (ZMod.natCast_eq_zero_iff (p^2+p+1) q).2 div
  push_cast at z
  have cube : (p:ZMod q)^3=1 := by linear_combination ((p:ZMod q)-1)*z
  have small (k : ℕ) (h0 : 0<k) (h : k<q) : (k:ZMod q)≠0 :=
    fun e => (Nat.not_le_of_gt h) (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff _ _).1 e))
  have two : (2:ZMod q)≠0 := small 2 (by decide) (by omega)
  have three : (3:ZMod q)≠0 := small 3 (by decide) big
  have N : (6912:ZMod q)≠0 := by
    rw [show (6912:ZMod q)=2^8*3^3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ two) (pow_ne_zero _ three)
  dsimp only
  intro E
  have ec := congrArg (fun a : ℤ=>(a:ZMod q)) E
  push_cast at ec
  rw [cube] at ec
  rcases sign with rfl|rfl
  · norm_num at ec
    exact N (by linear_combination ec)
  · have J : (6912:ZMod q)*(3:ZMod q)^6=0 := by linear_combination ec
    exact (mul_ne_zero N (pow_ne_zero _ three)) J

end ThreeCubesResearch.FixedThirdElliptic
