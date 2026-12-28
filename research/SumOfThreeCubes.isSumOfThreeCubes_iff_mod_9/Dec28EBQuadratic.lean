import Dec28EBNormalize

namespace ThreeCubesResearch.QuadraticContact

local notation "v" => padicValRat 3
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- No pure cube quadratic correction hits a signed integral three-cube output
at an integer of exact 3-adic order one. All coefficients and the argument
may have arbitrary denominators. The low contact value is nonzero. -/
theorem quadratic_excluded {n x y z : ℤ} (e : x^3+y^3+z^3=n)
    (h : 3∣n) (j : ¬9∣n)
    {a b c m f g σ d : ℚ}
    (r : ∀ t : ℚ,
      (a*t^2+b*t+c)^3+(m*t^2+f*t+g)^3 =
      (c^3+g^3)*(1+t+t^2)+(a^3+m^3)*t^3*(t+σ)^3)
    (l : c^3+g^3≠0) (base : (n:ℚ)*(1-d)=c^3+g^3)
    (hx : (x:ℚ)=a*d^2+b*d+c) (hz : (z:ℚ)=m*d^2+f*d+g) : False := by
  have xz := BinaryContact.units e h j
  have ny := (BinaryContact.units (x:=y) (y:=x) (z:=z) (by linear_combination e) h j).1
  have rem : E (d^3*((n:ℚ)-(a^3+m^3)*(d+σ)^3)) 0 := by
    apply ((integer ny).pow 3).ofEq
    have eq : (x:ℚ)^3+(y:ℚ)^3+(z:ℚ)^3=n := by exact_mod_cast e
    rw [hx,hz] at eq
    linear_combination eq-r d+(1+d+d^2)*base
  have k : a^3+m^3≠0 := by
    intro u
    rw [u,zero_mul,sub_zero] at rem
    have nd := (mul_ne_zero_iff.mp rem.ne).1
    have ed := order (show d≠0 by intro q; exact nd (by simp [q]))
    have := ((ed.pow 3).mul (level h j)).same rem
    omega
  have co := coefficients r
  have nm := co.right_ne l k
  have ls : g^3+c^3≠0 := by rw [add_comm];exact l
  have ks : m^3+a^3≠0 := by rw [add_comm];exact k
  have na := co.swap.right_ne ls ks
  rcases le_total (v a) (v m) with ip|ip
  · exact oriented na nm ip k l co base hx hz rem h j xz
  rw [add_comm (a^3) (m^3)] at rem
  rw [add_comm (c^3) (g^3)] at base
  exact oriented nm na ip ks ls co.swap base hz hx rem h j
    ⟨xz.2.1,xz.1,by rw [add_comm];exact xz.2.2⟩

#print axioms quadratic_excluded

end ThreeCubesResearch.QuadraticContact
