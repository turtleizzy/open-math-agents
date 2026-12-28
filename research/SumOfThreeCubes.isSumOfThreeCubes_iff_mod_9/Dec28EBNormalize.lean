import Dec28EBTangent

namespace ThreeCubesResearch.QuadraticContact

local notation "v" => padicValRat 3
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

variable {n x z : ℤ} {a b c m f g σ d p : ℚ}

private theorem normalized (na : a≠0) (np : p≠0) (ip : 0 ≤ v p) (k : p^3+1≠0)
    (l : c^3+g^3≠0) (r : Response 1 b c p f g σ)
    (base : a^3*(c^3+g^3)=(n:ℚ)*(1-d))
    (hx : (x:ℚ)=a*(d^2+b*d+c)) (hz : (z:ℚ)=a*(p*d^2+f*d+g))
    (rem : E (d^3*((n:ℚ)-a^3*(p^3+1)*(d+σ)^3)) 0)
    (h : 3∣n) (j : ¬9∣n) (xz : ¬3∣x ∧ ¬3∣z ∧ ¬3∣x+z) : False := by
  obtain ⟨t,u,rfl,rfl,rfl,rfl⟩ := r.resolve
  have o : Output n x z a p σ t u d := ⟨na,np,ip,k,l,r,base,hx,hz,rem⟩
  by_cases nt : t=0
  · subst t
    exact o.tangent_excluded h j xz
  exact o.variable_excluded (level h j) xz.1 xz.2.2 nt

theorem oriented (na : a≠0) (nm : m≠0) (ip : v a ≤ v m) (k : a^3+m^3≠0)
    (l : c^3+g^3≠0) (r : Response a b c m f g σ)
    (base : (n:ℚ)*(1-d)=c^3+g^3)
    (hx : (x:ℚ)=a*d^2+b*d+c) (hz : (z:ℚ)=m*d^2+f*d+g)
    (rem : E (d^3*((n:ℚ)-(a^3+m^3)*(d+σ)^3)) 0)
    (h : 3∣n) (j : ¬9∣n) (xz : ¬3∣x ∧ ¬3∣z ∧ ¬3∣x+z) : False := by
  have nf := r.scale a⁻¹
  rw [mul_inv_cancel₀ na] at nf
  have top : a^3*((m*a⁻¹)^3+1)=a^3+m^3 := by field_simp;ring
  have lowe : a^3*((c*a⁻¹)^3+(g*a⁻¹)^3)=c^3+g^3 := by field_simp
  have nt : (m*a⁻¹)^3+1≠0 := (mul_ne_zero_iff.mp (show a^3*((m*a⁻¹)^3+1)≠0 from top ▸ k)).2
  have nl : (c*a⁻¹)^3+(g*a⁻¹)^3≠0 :=
    (mul_ne_zero_iff.mp (show a^3*((c*a⁻¹)^3+(g*a⁻¹)^3)≠0 from lowe ▸ l)).2
  refine normalized na (mul_ne_zero nm (inv_ne_zero na)) ?_ nt nl nf
    (lowe.trans base.symm) ?_ ?_ ?_ h j xz
  · rw [←div_eq_mul_inv,padicValRat.div nm na]
    omega
  · rw [hx]
    field_simp
  · rw [hz]
    field_simp
  rw [top]
  exact rem

#print axioms oriented

end ThreeCubesResearch.QuadraticContact
