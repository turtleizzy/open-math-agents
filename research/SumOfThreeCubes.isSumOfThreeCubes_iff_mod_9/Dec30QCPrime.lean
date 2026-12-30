import Dec30QCRoot

/-! Cubic residues forced at all split prime divisors of a² + ab + b².
The auxiliary factor c can clear denominators away from the test prime. -/
namespace ThreeCubesResearch.QC

variable {p : ℕ} [Fact p.Prime] {a b c n r s u : ℤ}

theorem divide_at_pole (hd : a^3-b^3 ≡ 0 [ZMOD p]) (hs : s ≡ 0 [ZMOD p]) (sn : s≠0)
    (he : 2*c*pNum a b (n*r^3) s = u*qNum a b r (n*r^3) s)
    (hc : (c:ZMod p)≠0) (h2 : (2:ZMod p)≠0) :
    ∃ d t : ℤ, IsCoprime d t ∧
      reduced ((a:ZMod p)^3) ((b:ZMod p)^3) (a*d) (n*r^3) 0 t = 0 := by
  obtain ⟨g,t,d,hg,hf,co⟩ := TripleReciprocity.remove_gcd sn (a^3-b^3)
  have gn : g≠0 := by
    intro h
    exact sn (by rw [hg,h,zero_mul])
  have pg : (p:ℤ) ∣ g := by
    obtain ⟨x,y,hw⟩ := co
    have h₁ : (p:ℤ) ∣ s := by simpa using (Int.modEq_zero_iff_dvd.mp hs)
    have h₂ : (p:ℤ) ∣ a^3-b^3 := by simpa using (Int.modEq_zero_iff_dvd.mp hd)
    rw [show g=x*s+y*(a^3-b^3) by rw [hg,hf]; linear_combination -g*hw]
    exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)
  obtain ⟨l,hl⟩ := q_reduce a b r (n*r^3) g d t hf
  rw [hg,hl,p_reduce _ _ _ _ _ _ hf] at he
  have hn : 2*c*reduced (a^3) (b^3) (a*d) (n*r^3) s t = u*g*l := by
    apply mul_left_cancel₀ (pow_ne_zero 9 gn)
    rw [hg]
    linear_combination he
  have hv := congrArg (Int.cast : ℤ → ZMod p) hn
  rw [Int.cast_mul, cast_reduced] at hv
  have hvp : (g:ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr pg
  have hvs : (s:ZMod p)=0 := by rw [hg,Int.cast_mul,hvp,zero_mul]
  push_cast at hv
  rw [hvp,hvs,mul_zero,zero_mul] at hv
  exact ⟨d,t,co.symm,(mul_eq_zero.mp hv).resolve_left (mul_ne_zero h2 hc)⟩

theorem prime_cube (hp : p.Prime) (sp : p%3=1)
    (hab : IsCoprime a b) (hrs : IsCoprime r s) (sn : s≠0)
    (he : 2*c*pNum a b (n*r^3) s = u*qNum a b r (n*r^3) s)
    (hc : ¬(p:ℤ)∣c) (hd : (p:ℤ)∣a^2+a*b+b^2) :
    ∃ w : ZMod p, w^3=n := by
  have h2 : (2:ZMod p) ≠ 0 := by
    have h : ((2:ℕ):ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hp Nat.prime_two]
      omega
    exact_mod_cast h
  have h3 : (3:ZMod p) ≠ 0 := by
    have h : ((3:ℕ):ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hp Nat.prime_three]
      omega
    exact_mod_cast h
  have h₁ : (p:ℤ)∣a^3-b^3 := by
    rw [show a^3-b^3=(a^2+a*b+b^2)*(a-b) by ring]
    exact dvd_mul_of_dvd_left hd _
  have ha := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h₁
  push_cast at ha
  have e := sub_eq_zero.mp ha
  have hb : (b:ZMod p)≠0 := by
    intro h
    exact (pow_ne_zero 3 (cop_ne hab.symm h)) (e.trans (by simp [h]))
  have h₀ : (c:ZMod p)≠0 := by rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_cases hs : (s:ZMod p)=0
  · by_cases hn : (n:ZMod p) = 0
    · exact ⟨0,by simp [hn]⟩
    have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hs
    obtain ⟨d,t,co,ht⟩ := divide_at_pole (Int.modEq_zero_iff_dvd.mpr h₁)
      (Int.modEq_zero_iff_dvd.mpr hv) sn he h₀ h2
    rw [e] at ht
    exact cusp_root h2 h3 hb hn (cop_ne hrs.symm hs) (fun h =>
      cop_ne co ((mul_eq_zero.mp h).resolve_left (fun h' => pow_ne_zero 3 hb
        (e.symm.trans (by simp [h']))))) ht
  · have hv := congrArg (Int.cast : ℤ → ZMod p) he
    simp only [Int.cast_mul,cast_p,cast_q] at hv
    push_cast at hv
    unfold qNum hNum at hv
    rw [ha] at hv
    simp only [mul_zero,zero_mul] at hv
    exact finite_root h2 h3 hb hs e ((mul_eq_zero.mp hv).resolve_left (mul_ne_zero h2 h₀))

#print axioms divide_at_pole
#print axioms prime_cube

end ThreeCubesResearch.QC
