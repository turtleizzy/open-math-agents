import Dec30NXTorCriterion

/-! An elementary separation inequality for a ratio that is a rational cube. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {p q x y : ℤ}

theorem Trivial.write (h : Trivial p q) :
    ∃ i j x y : ℤ, p=(i*p+j*q)*x^3 ∧ q=(i*p+j*q)*y^3 := by
  obtain ⟨s,hs⟩ := h
  let u := s.num
  let v := (s.den:ℤ)
  have vn : v≠0 := by unfold v;exact_mod_cast s.den_ne_zero
  have e : p*v^3=q*u^3 := by
    rw [←s.num_div_den] at hs
    have := s.den_ne_zero
    field_simp at hs
    unfold u v
    exact_mod_cast hs
  obtain ⟨g,x,y,z,hg,hu,hv,hz,pr⟩ := normalize vn u 0
  have h0 : z=0 := (mul_eq_zero.mp hz.symm).resolve_left hg
  subst z
  obtain ⟨i,j,k,hk⟩ := pr.cube
  have e' : p*y^3=q*x^3 := by
    rw [hu,hv,mul_pow,mul_pow] at e
    apply mul_left_cancel₀ (pow_ne_zero 3 hg)
    linear_combination e
  exact ⟨i,j,x,y,by linear_combination -p*hk+j*e',by linear_combination -q*hk-i*e'⟩

theorem cube_gap (e : x≠y) (p : 0<x*y) :
    729*((x*y)^3)^2 ≤ (x^3-y^3)^6 := by
  have h : 1≤(x-y)^2 := by
    rcases lt_or_gt_of_ne e with h|h
    · nlinarith [show x+1≤y by omega]
    nlinarith [show y+1≤x by omega]
  have a : 3*(x*y)≤x^2+x*y+y^2 := by nlinarith [sq_nonneg (x-y)]
  have b : (3*(x*y))^2≤(x^3-y^3)^2 := by
    calc
      _ ≤ (x^2+x*y+y^2)^2 := pow_le_pow_left₀ (by positivity) a _
      _ ≤ (x-y)^2*(x^2+x*y+y^2)^2 :=
        le_mul_of_one_le_left (sq_nonneg _) h
      _ = _ := by ring
  calc
    _ = ((3*(x*y))^2)^3 := by ring
    _ ≤ ((x^3-y^3)^2)^3 := pow_le_pow_left₀ (sq_nonneg _) b 3
    _ = _ := by ring

theorem Trivial.gap (h : Trivial p q) (hp : 0<p*q) (he : p≠q) :
    ∃ i j : ℤ, i*p+j*q≠0 ∧ 729*(i*p+j*q)^2*(p*q)^2 ≤ (p-q)^6 := by
  obtain ⟨i,j,x,y,hx,hy⟩ := h.write
  let g := i*p+j*q
  have h1 : p*q=g^2*(x*y)^3 := by unfold g;linear_combination q*hx+(i*p+j*q)*x^3*hy
  have h2 : p-q=g*(x^3-y^3) := by unfold g;linear_combination hx-hy
  have pxy : 0<x*y := by
    by_contra! hn
    rw [h1,show (x*y)^3=x*y*(x*y)^2 by ring] at hp
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _))) hp
  have neq : x≠y := by intro h;rw [h] at hx; exact he (hx.trans hy.symm)
  have hn : g≠0 := by intro e;rw [h1,e] at hp; simp at hp
  refine ⟨i,j,hn,?_⟩
  change 729*g^2*(p*q)^2≤_
  rw [h1,h2]
  calc
    _ = g^6*(729*((x*y)^3)^2) := by ring
    _ ≤ g^6*(x^3-y^3)^6 := mul_le_mul_of_nonneg_left (cube_gap neq pxy) (by positivity)
    _ = _ := by ring

#print axioms Trivial.write
#print axioms Trivial.gap

end Toric

end ThreeCubesResearch.NX
