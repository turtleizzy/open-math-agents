import Dec27SixthPlane

/-! The two coefficients give infinitely many primitive planes at each
nonzero level. Every singular direction above a unit level gives a cube root. -/
namespace ThreeCubesResearch.SixthPlane
open ResidualPadic

def parameter (n m : ℤ) := n^2*(11340*m)^3
def U (n m : ℤ) := den (parameter n m)
def V (n m : ℤ) := num (parameter n m)

variable {p : ℕ} [Fact p.Prime] {n m : ℤ}

theorem primitive (n m : ℤ) : IsCoprime (U n m) (V n m) := by
  refine ⟨1,114^3*n^2*5^3*2268^2*m^3,?_⟩
  unfold U V den num parameter
  ring

theorem residue_direction (n m : ℤ) {p : ℕ} (h : (11340:ZMod p)=0 ∨ (n:ZMod p)=0) :
    (U n m:ZMod p)=1 ∧ (V n m:ZMod p)=0 := by
  unfold U V den num parameter
  push_cast
  rcases h with h|h <;> simp [h]

theorem not_both (n m : ℤ) :
    (U n m:ZMod p)≠0 ∨ (V n m:ZMod p)≠0 := by
  obtain ⟨a,b,h⟩ := primitive n m
  have e := congrArg (Int.cast : ℤ → ZMod p) h
  push_cast at e
  by_contra! hz
  simp [hz.1,hz.2] at e

theorem singular_cube (h : (U n m:ZMod p)=0 ∨ (U n m:ZMod p)^6=(V n m:ZMod p)^6) :
    ∃ a : ZMod p, a^3=n := by
  have h' : den (parameter n m:ZMod p)=0 ∨
      den (parameter n m:ZMod p)^6=num (parameter n m:ZMod p)^6 := by
    simpa only [U,V,den,num,Int.cast_add,Int.cast_one,Int.cast_neg,Int.cast_ofNat,
      Int.cast_mul,Int.cast_pow] using h
  obtain ⟨a,ha⟩ := split h'
  have hz : a≠0 := by
    intro e
    rw [e,zero_pow (by decide : 3≠0)] at ha
    simp [←ha,den,num] at h'
  refine ⟨((n:ZMod p)*(11340*m))/a,?_⟩
  rw [div_pow,div_eq_iff (pow_ne_zero _ hz),ha]
  unfold parameter
  push_cast
  ring

private theorem seven : ∀ r : ZMod 7, r≠0 → ∃ x y : ZMod 7,
    x^3+2*(0^6-1^6)*y^3=r ∧ (3*x^2≠0 ∨ 3*(2*(0^6-1^6))*y^2≠0) := by decide

private theorem five : ∀ r : ZMod 5, ∃ x : ZMod 5, x^3=r := by decide

theorem unit_level (hp : 5≤p) (hn : (n:ZMod p)≠0) (m : ℤ) :
    Has ℤ_[p] n (U n m) (V n m) := by
  have hc := of_cube (p:=p) (by omega) hn (u:=U n m) (v:=V n m)
  by_cases h5 : p=5
  · subst p
    exact hc (five _) (not_both _ _)
  by_cases h7 : p=7
  · subst p
    obtain ⟨hu,hv⟩ := residue_direction n m (p:=7) (Or.inl (by decide))
    refine of_smooth (by rw [hu];exact one_ne_zero) ?_
    unfold Smooth
    push_cast
    rw [hu,hv]
    exact seven _ hn
  have big : 11≤p := by
    have h := (Fact.out : p.Prime)
    by_contra! he
    interval_cases p <;> contradiction
  by_cases h : (U n m:ZMod p)=0 ∨ (U n m:ZMod p)^6=(V n m:ZMod p)^6
  · exact hc (singular_cube h) (not_both _ _)
  push Not at h
  refine of_smooth h.1 (regular big ?_ hn)
  have h2 : (2:ZMod p)≠0 := by
    simpa using prime_ne_zero (p:=p) (q:=2) (by decide) (by omega)
  push_cast
  exact mul_ne_zero h2 (sub_ne_zero.mpr (Ne.symm h.2))

theorem multiple_level (hp : 5≤p) (hn : (n:ZMod p)=0) (m : ℤ)
    (hc : ∃ x : ZMod p, x^3=2) : Has ℤ_[p] n (U n m) (V n m) := by
  obtain ⟨hu,hv⟩ := residue_direction n m (Or.inr hn)
  obtain ⟨x,hx⟩ := hc
  have h2 : (2:ZMod p)≠0 := by
    simpa using prime_ne_zero (p:=p) (q:=2) (by decide) (by omega)
  have h3 : (3:ZMod p)≠0 := by
    simpa using prime_ne_zero (p:=p) (q:=3) (by decide) (by omega)
  refine of_smooth (by rw [hu];exact one_ne_zero) ⟨x,1,?_,Or.inr ?_⟩
  · push_cast
    rw [hv,hu,hx,hn]
    ring
  · push_cast
    simp [hv,hu,h2,h3]

#print axioms unit_level
#print axioms multiple_level
end ThreeCubesResearch.SixthPlane
