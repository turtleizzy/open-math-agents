import Dec28EBMatch

namespace ThreeCubesResearch.QuadraticContact

open Polynomial

variable {n x y z : ℤ} {Y Z : ℚ[X]} {L K σ d : ℚ}

private theorem linear_impossible (e : x^3+y^3+z^3=n) (h : 3∣n) (j : ¬9∣n)
    (u : L≠0) (r : ∀ t : ℚ, (Y.eval t)^3+(Z.eval t)^3=L*(1+t+t^2)+K*t^3)
    (base : (n:ℚ)*(1-d)=L) (hx : (x:ℚ)=Y.eval d) (hz : (z:ℚ)=Z.eval d) : False := by
  obtain ⟨p,q⟩ := linear_degree u r
  have rr (t : ℚ) := r t
  simp_rw [degree_one p,degree_one q] at rr
  obtain ⟨l,c,f,_⟩ := match_low (a:=0) (m:=0) (b:=Y.coeff 1) (c:=Y.coeff 0)
    (f:=Z.coeff 1) (g:=Z.coeff 0) (L:=L) (H:=K) (K:=0) (σ:=0) (by simpa using rr)
  rw [l] at u c f base
  apply BinaryContact.contact_excluded n x y z e h j _ (Y.coeff 1) _ (Z.coeff 1) d u c
    (by simpa using f) base
  · rw [hx,degree_one p]
    ring
  rw [hz,degree_one q]
  ring

private theorem pure_impossible (e : x^3+y^3+z^3=n) (h : 3∣n) (j : ¬9∣n)
    (u : L≠0)
    (r : ∀ t : ℚ, (Y.eval t)^3+(Z.eval t)^3=L*(1+t+t^2)+K*t^3*(t+σ)^3)
    (base : (n:ℚ)*(1-d)=L) (hx : (x:ℚ)=Y.eval d) (hz : (z:ℚ)=Z.eval d) : False := by
  obtain ⟨p,q⟩ := quadratic_degree u r
  have rr (t : ℚ) := r t
  simp_rw [degree_two p,degree_two q] at rr
  obtain ⟨l,_,_,k⟩ := match_low (a:=Y.coeff 2) (m:=Z.coeff 2) (b:=Y.coeff 1) (c:=Y.coeff 0)
    (f:=Z.coeff 1) (g:=Z.coeff 0) (L:=L) (H:=0) (K:=K) (σ:=σ) (by simpa using rr)
  rw [l] at u rr base
  rw [k] at rr
  rw [degree_two p] at hx
  rw [degree_two q] at hz
  exact quadratic_excluded e h j rr u base hx hz

/-- A nontrivial contact with a proportional cube of an affine polynomial
cannot produce a three-cube representation when the level has order one
at 3. Both coordinate polynomials can have arbitrary degree. -/
theorem polynomial_excluded (e : x^3+y^3+z^3=n) (h : 3∣n) (j : ¬9∣n)
    {κ α β : ℚ} (u : d≠1)
    (r : ∀ t : ℚ, (Y.eval t)^3+(Z.eval t)^3 =
      (n:ℚ)*(1-d)*(1+t+t^2)+κ*t^3*(α*t+β)^3)
    (hx : (x:ℚ)=Y.eval d) (hz : (z:ℚ)=Z.eval d) : False := by
  have l := mul_ne_zero (level h j).ne (sub_ne_zero.mpr (Ne.symm u))
  by_cases s : α=0
  · subst α
    refine linear_impossible e h j l (K:=κ*β^3) ?_ rfl hx hz
    intro t
    linear_combination r t
  refine pure_impossible e h j l (K:=κ*α^3) (σ:=β/α) ?_ rfl hx hz
  intro t
  rw [r]
  field_simp

#print axioms polynomial_excluded

end ThreeCubesResearch.QuadraticContact
