import Dec27IDGridPair

/-! Three-coordinate affine transfer from rational points of denominator two. -/
namespace ThreeCubesResearch.ID.Affine

variable {n G a b c u v w k h : ℤ}

def Primitive (x y z : ℤ) : Prop :=
  ∀ g : ℤ, g∣x → g∣y → g∣z → g∣1

/-- The unscaled source point has coordinates (a,b,c)/2. -/
structure Jet (n G a b c u v w : ℤ) : Prop where
  source : a^3+b^3+c^3=8*n
  base : u^3+v^3+w^3=G
  first : u^2*a+v^2*b+w^2*c=2*G
  second : u*a^2+v*b^2+w*c^2=12*G

/-- The output is obtained by shifting the scaled source by three coordinates. -/
theorem Jet.transfer (j : Jet n G a b c u v w) (e : n*(k-2*h)=27*k*G) :
    (3*k*u+h*a)^3+(3*k*v+h*b)^3+(3*k*w+h*c)^3=n*k^3 := by
  linear_combination h^3*j.source + 27*k^3*j.base + 27*k^2*h*j.first +
    9*k*h^2*j.second - (k^2+2*k*h+4*h^2)*e

theorem Jet.scaled (j : Jet n G a b c u v w) (k : ℤ) :
    (k*a)^3+(k*b)^3+(k*c)^3=8*(n*k^3) := by
  linear_combination k^3*j.source

theorem small_cube {g : ℤ} (h : g^3∣129) : g∣1 := by
  have h' : |g|^3∣129 := by
    rw [←abs_pow,abs_dvd]
    exact h
  have hu := Int.le_of_dvd (by decide : (0:ℤ)<129) h'
  have h₅ : |g|≤5 := by
    by_contra! hh
    have := pow_le_pow_left₀ (by decide : (0:ℤ)≤6) hh 3
    omega
  obtain ⟨hl,hr⟩ := abs_le.mp h₅
  interval_cases g <;> revert h <;> decide

theorem primitive_of_coprime {x y z : ℤ} (e : x^3+y^3+z^3=129*k^4)
    (hc : IsCoprime k (7*x-17*(y+z))) : Primitive x y z := by
  intro g hx hy hz
  have h : g^3 ∣ 129*k^4 := by
    rw [←e]
    exact dvd_add (dvd_add (pow_dvd_pow_of_dvd hx _) (pow_dvd_pow_of_dvd hy _))
      (pow_dvd_pow_of_dvd hz _)
  have h' : g ∣ 7*x-17*(y+z) := dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right (dvd_add hy hz) _)
  have hco : IsCoprime g k := hc.symm.of_isCoprime_of_dvd_left h'
  exact small_cube ((show IsCoprime (g^3) (k^4) from hco.pow).dvd_of_dvd_mul_right h)

#print axioms Jet.transfer
#print axioms Jet.scaled
#print axioms primitive_of_coprime

end ThreeCubesResearch.ID.Affine
