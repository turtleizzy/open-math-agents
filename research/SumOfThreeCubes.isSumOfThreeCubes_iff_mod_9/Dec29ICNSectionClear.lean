import Dec29ICNSectionHit

/-! An integral norm comparison with both denominators removed. -/
namespace ThreeCubesResearch.ICN.Section

private theorem denominator (a b c : ℚ) :
    ∃ t x y z : ℤ, t≠0 ∧ (x:ℚ)=t*a ∧ (y:ℚ)=t*b ∧ (z:ℚ)=t*c := by
  refine ⟨a.den*(b.den:ℤ)*c.den,a.num*b.den*c.den,a.den*b.num*(c.den:ℤ),a.den*(b.den:ℤ)*c.num,
    by positivity,?_,?_,?_⟩
  all_goals push_cast
  · have h := (div_eq_iff (show (a.den:ℚ) ≠ 0 by positivity)).mp a.num_div_den
    rw [h];ring
  · have h := (div_eq_iff (show (b.den:ℚ) ≠ 0 by positivity)).mp b.num_div_den
    rw [h];ring
  · have h := (div_eq_iff (show (c.den:ℚ) ≠ 0 by positivity)).mp c.num_div_den
    rw [h];ring

private theorem normScale (n : ℤ) (a b c : ℚ) (t : ℤ) :
    ∃ s x y z : ℤ, s≠0 ∧ (norm n x y z:ℤ) = ((s:ℚ)*t)^3*norm (n:ℚ) a b c := by
  obtain ⟨s,x,y,z,hs,hx,hy,hz⟩ := denominator a b c
  refine ⟨s,t*x,t*y,t*z,hs,?_⟩
  unfold norm
  push_cast
  rw [hx,hy,hz]
  ring

theorem Shares.clear {n A B : ℤ} (h : Shares n A B) (ha : A≠0) :
    ∃ a b c d e f : ℤ, norm n a b c ≠ 0 ∧ A*norm n d e f=B*norm n a b c := by
  obtain ⟨q,a,b,c,d,e,f,hx,hy⟩ := h
  obtain ⟨s,x,y,z,hs,h1,h2,h3⟩ := denominator a b c
  obtain ⟨t,l,m,r,ht,h4⟩ := normScale n d e f s
  have h5 : (norm n (t*x) (t*y) (t*z):ℤ) = ((t:ℚ)*s)^3*norm (n:ℚ) a b c := by
    unfold norm
    push_cast
    rw [h1,h2,h3]
    ring
  refine ⟨t*x,t*y,t*z,l,m,r,?_,?_⟩
  · have nz : (A:ℚ)≠0 := by exact_mod_cast ha
    rw [hx] at nz
    intro bad
    rw [bad,Int.cast_zero] at h5
    have st : (t:ℚ)*s ≠ 0 := mul_ne_zero (by exact_mod_cast ht) (by exact_mod_cast hs)
    exact (mul_ne_zero (pow_ne_zero 3 st) (mul_ne_zero_iff.mp nz).2) h5.symm
  apply (Int.cast_injective (α:=ℚ))
  rw [Int.cast_mul,Int.cast_mul,h4,h5,hx,hy]
  ring

#print axioms Shares.clear
end ThreeCubesResearch.ICN.Section
