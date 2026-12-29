import Dec29AGITransfer

namespace ThreeCubesResearch.AGI.Kummer

section Algebra
variable {R : Type*} [CommRing R]

def A (T n : R) := T^3+4*n
def B (T n : R) := T^3+n

/-- Surface identity after clearing the denominator 64 m² B³. -/
theorem family (T n m : R) :
    27*m^2*(m^2-T^4)^3 + (m^2-T^4)*(9*T^2*m^2-(A T n)^2)^2 +
    (T*A T n-m^2)*(3*m^2+T*A T n)^3=256*m^2*(B T n)^3*n := by
  unfold A B
  ring

theorem difference (T n m : R) :
    9*T^2*m^2-(A T n)^2=4*B T n*(2*T^3-4*n)+9*T^2*(m^2-T^4) := by
  unfold A B
  ring

def poly (T n X Y Z : R) :=
  T^6+3*(X+Z)*T^5+9*X*Z*T^4-(4*n+3*(X+Z)*(X-Z)^2)*T^3-
    6*(X+Z)*n*T^2+n*((X+Z)^3+4*Y^3)

theorem eliminate {T n X Y Z m : R} (h : X^3+Y^3+Z^3=n)
    (hs : 3*m^2=3*T^4+4*(X+Z)*B T n)
    (hr : 3*m*(X-Z)=2*T^3+3*(X+Z)*T^2-4*n) :
    4*poly T n X Y Z=0 := by
  unfold poly
  unfold B at hs
  linear_combination 16*n*h + 3*(X-Z)^2*hs -
    (3*m*(X-Z)+2*T^3+3*(X+Z)*T^2-4*n)*hr
end Algebra

theorem obstruction {T n X Y Z m : ℤ} (h3 : 3 ∣ n) (h9 : ¬ 9 ∣ n)
    (h : X^3+Y^3+Z^3=n)
    (hr : 3*m*(X-Z)=2*T^3+3*(X+Z)*T^2-4*n) : False := by
  have hp : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have xr : 3 ∣ X-Z := (ordinary_one
    (show 3 ∣ X^3+Z^3+Y^3 by omega) (show ¬ 9 ∣ X^3+Z^3+Y^3 by omega)).1
  obtain ⟨c,hc⟩ := h3
  have hd : 3 ∣ 2*T^3 := by
    refine ⟨m*(X-Z)-(X+Z)*T^2+4*c,?_⟩
    linear_combination -hr+4*hc
  obtain ⟨d,hd⟩ := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hd).resolve_left (by norm_num))
  obtain ⟨u,hu⟩ := xr
  have h4 : 9 ∣ 4*n := by
    refine ⟨6*d^3+3*(X+Z)*d^2-m*u,?_⟩
    rw [hd] at hr
    linear_combination hr-3*m*hu
  omega

#print axioms family
#print axioms difference
#print axioms eliminate
#print axioms obstruction

end ThreeCubesResearch.AGI.Kummer
