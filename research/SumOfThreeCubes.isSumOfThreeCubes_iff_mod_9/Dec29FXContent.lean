import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

/-!
The elementary symmetric functions of an integral triple detect
simultaneous cubes by two scalar greatest common divisors when the
product is a cube. The identities also cover repeated roots and zeros.
-/

namespace ThreeCubesResearch.FX

def content (a b c : ℤ) : ℕ := a.natAbs.gcd (b.natAbs.gcd c.natAbs)

theorem dvd_content {d : ℕ} {a b c : ℤ} :
    d ∣ content a b c ↔ (d:ℤ) ∣ a ∧ (d:ℤ) ∣ b ∧ (d:ℤ) ∣ c := by
  simp only [content, Nat.dvd_gcd_iff, Int.natCast_dvd]

theorem content_mul (k a b c : ℤ) :
    content (k*a) (k*b) (k*c) = k.natAbs * content a b c := by
  simp only [content, Int.natAbs_mul, Nat.gcd_mul_left]

private theorem prime_pow {p : ℕ} (hp : p.Prime) {a : ℤ} {k : ℕ}
    (h : (p:ℤ) ∣ a^k) : (p:ℤ) ∣ a := by
  rw [Int.natCast_dvd, Int.natAbs_pow] at h
  exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow h)

private theorem primitive {a b c h : ℤ}
    (q : content a b c = 1) (det : a*b*c = h^3) :
    content ((a+b+c)^2) (a*b+b*c+c*a) (h^2) = 1 := by
  by_contra bad
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd bad
  obtain ⟨u,v,w⟩ := dvd_content.mp d
  have t := prime_pow hp u
  have z := dvd_pow (prime_pow hp w) (by decide : 3 ≠ 0)
  have root : ∀ x : ℤ, x^3=(a+b+c)*x^2-(a*b+b*c+c*a)*x+a*b*c → (p:ℤ) ∣ x := by
    intro x hx
    apply prime_pow hp (k:=3)
    rw [hx, det]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_left t _) (dvd_mul_of_dvd_left v _)) z
  have d' : p ∣ content a b c :=
    dvd_content.mpr ⟨root a (by ring),root b (by ring),root c (by ring)⟩
  exact hp.not_dvd_one (q ▸ d')

private theorem scale {d : ℕ} {a b c h : ℤ}
    (pos : d ≠ 0) (q : content ((d:ℤ)*a) (d*b) (d*c) = d)
    (det : ((d:ℤ)*a)*(d*b)*(d*c)=h^3) :
    content ((d*a+d*b+d*c)^2) ((d*a)*(d*b)+(d*b)*(d*c)+(d*c)*(d*a)) (h^2) = d^2 := by
  have u : (d:ℤ) ≠ 0 := by exact_mod_cast pos
  rw [content_mul, Int.natAbs_natCast] at q
  have one : content a b c = 1 := mul_left_cancel₀ pos (q.trans (mul_one _).symm)
  have eq : h^3 = (d:ℤ)^3*(a*b*c) := by rw [←det]; ring
  have dh : (d:ℤ) ∣ h := (Int.pow_dvd_pow_iff (n:=3) (by decide)).mp ⟨_,eq⟩
  obtain ⟨r,rfl⟩ := dh
  rw [mul_pow] at eq
  have det' : a*b*c = r^3 := (mul_left_cancel₀ (pow_ne_zero 3 u) eq).symm
  rw [show ((d:ℤ)*a+d*b+d*c)^2 = (d:ℤ)^2*(a+b+c)^2 by ring,
    show ((d:ℤ)*a)*(d*b)+(d*b)*(d*c)+(d*c)*(d*a) =
      (d:ℤ)^2*(a*b+b*c+c*a) by ring,
    mul_pow, content_mul, primitive one det', Int.natAbs_pow, Int.natAbs_natCast, mul_one]

/-- A scalar gcd in the coefficients recovers the square of the input content. -/
theorem content_eq {a b c h : ℤ} (det : a*b*c = h^3) :
    content ((a+b+c)^2) (a*b+b*c+c*a) (h^2) = (content a b c)^2 := by
  generalize eq : content a b c = d
  obtain ⟨u,v,w⟩ := dvd_content.mp (show d ∣ content a b c by rw [eq])
  by_cases z : d = 0
  · rw [z] at u v w ⊢
    simp only [Nat.cast_zero, zero_dvd_iff] at u v w
    subst a b c
    have hh : h = 0 := by simpa using det.symm
    simp [content,hh]
  obtain ⟨x,rfl⟩ := u
  obtain ⟨y,rfl⟩ := v
  obtain ⟨z',rfl⟩ := w
  exact scale z eq det

/-- The adjugate has eigenvalues the pairwise products. -/
theorem adj_content_eq {a b c h : ℤ} (det : a*b*c = h^3) :
    content ((a*b+b*c+c*a)^2) ((a+b+c)*h^3) (h^4) =
      (content (a*b) (b*c) (c*a))^2 := by
  have u : (a*b)*(b*c)*(c*a) = (h^2)^3 := by
    rw [show (h^2)^3=(h^3)^2 by ring,←det]
    ring
  rw [show (a+b+c)*h^3 = (a*b)*(b*c)+(b*c)*(c*a)+(c*a)*(a*b) by rw [←det]; ring,
    show h^4 = (h^2)^2 by ring]
  exact content_eq u

#print axioms content_eq
#print axioms adj_content_eq

end ThreeCubesResearch.FX
