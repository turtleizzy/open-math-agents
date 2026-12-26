import Dec26WildFace

/-! Small critical shapes, the next forced term, and the list of possible
breaks below degree 24. The input equations are residue-field equations. -/
namespace ThreeCubesResearch.Wild

open Polynomial
local notation "F" => ZMod 3
local notation "R" => (ZMod 3)[X]

theorem no_cube_coeff (H : R) {k : ℕ} (h : ¬3∣k) : (H^3).coeff k=0 := by
  by_contra hh
  exact h (derivative_support (cube_derivative H) hh)

theorem small_shape {κ u v w : F} {H : R} {j : ℕ}
    (nz : κ≠0) (hj : j=1 ∨ j=2) (lt : w=0 → u=0)
    (eq : (C κ+C u*X)^3-(C κ+C u*X)*(C v*X+C w*X^2)^2 +
      X^j*H^3 = C (κ^3)) : u=0 ∧ (v=0 ∨ w=0) := by
  by_cases hw : w=0
  · exact ⟨lt hw,Or.inr hw⟩
  have pol : X^j*H^3=C (κ*v^2)*X^2 +
      C (u*v^2+2*κ*v*w-u^3)*X^3 + C (2*u*v*w+κ*w^2)*X^4 + C (u*w^2)*X^5 := by
    rw [add_pow_char _ _ 3] at eq
    simp only [map_mul,map_pow,map_add,map_sub,map_ofNat] at eq ⊢
    linear_combination eq
  have fst := congrArg (fun p : R => p.coeff 2) pol
  have snd := congrArg (fun p : R => p.coeff 3) pol
  have thd := congrArg (fun p : R => p.coeff 4) pol
  have cu := no_cube_coeff H (by decide : ¬3∣1)
  have cv := no_cube_coeff H (by decide : ¬3∣2)
  rcases hj with rfl|rfl
  · norm_num only [coeff_add,coeff_X_pow_mul',coeff_C_mul_X_pow,cu,cv,zero_add,add_zero,if_true,if_false] at fst snd
    have hv : v=0 := by
      by_contra hv'
      exact (mul_ne_zero nz (pow_ne_zero 2 hv')) fst.symm
    subst v
    simp at snd
    exact ⟨snd,Or.inl rfl⟩
  · norm_num only [coeff_add,coeff_X_pow_mul',coeff_C_mul_X_pow,cu,cv,zero_add,add_zero,if_true,if_false] at snd thd
    exfalso
    have q : κ*w=u*v := by
      have h : (κ*w-u*v)*w=0 := by
        have h3 : (3:F)=0 := by decide
        linear_combination -thd - u*v*w*h3
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hw)
    have h : u^3=0 := by
      have h3 : (3:F)=0 := by decide
      linear_combination snd + 2*v*q + u*v^2*h3
    have hu : u=0 := by simpa using h
    rw [hu,zero_mul] at q
    exact mul_ne_zero nz hw q

/-- A coefficient read from the equation and another from its derivative
force the next term, including its sign. -/
theorem forced_term {h A : ℕ} (hh : h=1 ∨ h=2)
    {κ lam e s d : F} (hk : κ≠0)
    (p : e+s= -κ) (diff : ((2*h:ℕ):F)*κ^2*s=0)
    (tie : κ*d=lam*e)
    (lat : e≠0 → (2*h*A) % (9*h) = h) :
    A%9=5 ∧ e= -κ ∧ s=0 ∧ d= -lam := by
  have hh' : ((2*h:ℕ):F)≠0 := by rcases hh with rfl|rfl <;> decide
  have hs := (mul_eq_zero.mp diff).resolve_left (mul_ne_zero hh' (pow_ne_zero 2 hk))
  rw [hs,add_zero] at p
  have eq := lat (p.symm ▸ neg_ne_zero.mpr hk)
  rw [p] at tie
  have ha : A%9=5 := by rcases hh with rfl|rfl <;> omega
  exact ⟨ha,p,hs,mul_left_cancel₀ hk (by rw [tie];ring)⟩

theorem early_tie {h A J k : ℕ} (hh : h=1 ∨ h=2) (ha : A%9=5)
    (bound : 9*h+J≤23) (hk : 0<k) (early : 2*k≤J)
    (lat : (A*J)%(9*h)=k) :
    (h=1 ∧ (J=11 ∧ k=1 ∨ J=13 ∧ k=2 ∨ J=2*k)) ∨
    (h=2 ∧ J=4 ∧ k=2) := by
  rw [Nat.mul_mod] at lat
  rcases hh with rfl|rfl
  · have r : A%(9*1)=5 := ha
    rw [r] at lat
    have h : 5*J%9=k := by simpa [Nat.mod_mul_mod] using lat
    omega
  · have r : A%(9*2)=5 ∨ A%(9*2)=14 := by omega
    have q : J%(9*2)=J := Nat.mod_eq_of_lt (by omega)
    have jb : J=2 ∨ J=3 ∨ J=4 ∨ J=5 := by omega
    rcases r with r|r <;> rw [r,q] at lat <;>
      rcases jb with rfl|rfl|rfl|rfl <;> norm_num at lat <;> omega

/-- Let w=q v(U) and z=q v(S) on one of the four possible faces.
No possible q supports a later value of S of valuation 1/3. -/
theorem next_face {q l w z : ℤ}
    (ht : (q=11 ∧ l=1) ∨ (q=13 ∧ l=2) ∨ (q=2 ∧ l=1) ∨ (q=4 ∧ l=2))
    (low : -l<w) (high : w≤0) (sum : 3*z=q+w-2*l) : w=0 ∧ ¬3∣q := by
  omega

#print axioms small_shape
#print axioms forced_term
#print axioms early_tie
#print axioms next_face

end ThreeCubesResearch.Wild
