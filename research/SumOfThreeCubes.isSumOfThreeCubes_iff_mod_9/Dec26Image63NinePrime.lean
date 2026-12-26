import Dec26Image63NineLocal

/-! The single cubic denominator test at 9p, uniform in p modulo nine. -/
namespace ThreeCubesResearch.PrimeImage
open EisensteinResidual CubicJacobi CubicFrobenius

variable {p q : ℕ}

def nineTest (p q : ℕ) : ZMod p :=
  (3:ZMod p)^(exponent q%3)*(q:ZMod p)^(((p-1)/3)%3)

theorem nine_restriction (hp : p.Prime) (sp : p%3=1) (nc : ∀ x : ZMod p, x^3≠3)
    {x y : ℚ} (hm : MinimalPair (9*p) x y)
    (hq : q.Prime) (nq : q≠3) (np : q≠p) (d : q∣x.den)
    (cond : q%3=2 ∨ ∃ a : ZMod q, a^3=9*p) :
    ∃ z : ZMod p, z^3=nineTest p q := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have sd : q%3≠2 → q%3=1 := by
    have nn : ¬3∣q := by rw [Nat.prime_dvd_prime_iff_eq Nat.prime_three hq];omega
    omega
  obtain ⟨_,ht,he⟩ := clear hm
  rw [Nat.cast_mul,Nat.cast_ofNat] at ht he
  have dq : (q:ℤ)∣(x.den:ℤ) := by exact_mod_cast d
  obtain ⟨C,B,⟨h1,hc,hB⟩|⟨hc,χ,ho,hχ,hB⟩⟩ := nine_mark sp nc ht he
  · have e : C=1*B^3 := by rw [one_mul,hB]
    have hz : root^exponent q*(1:Eis)=1 := by
      by_cases iq : q%3=2
      · exact inert_nine iq hc dq e ⟨one_pow _,fun f => by rw [map_one,one_pow]⟩
      exact split_nine (sd iq) hc dq (by simpa using cond.resolve_left iq) e
        (one_pow _) (fun f => by simp)
    rw [mul_one,primitive_root.pow_eq_one_iff_dvd] at hz
    have h0 : ((p-1)/3)%3=0 := by omega
    exact ⟨1,by rw [nineTest,h0,Nat.mod_eq_zero_of_dvd hz];simp⟩
  · have hq3 := char_cube ho (separated np.symm)
    have hz : root^exponent q*χ q=1 := by
      by_cases iq : q%3=2
      · exact inert_nine iq hc dq hB ⟨hq3,fun f => reciprocity np.symm iq f ho⟩
      exact split_nine (sd iq) hc dq (by simpa using cond.resolve_left iq) hB
        hq3 (fun f => split_reciprocity np.symm (sd iq) f ho)
    have n3 : (3:ZMod p)≠0 := by
      exact_mod_cast (show ((3:ℕ):ZMod p)≠0 by
        rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hp Nat.prime_three];omega)
    apply (kernel_iff ho (show nineTest p q≠0 from
      mul_ne_zero (pow_ne_zero _ n3) (pow_ne_zero _ (separated np.symm)))).mp
    have heq : ∀ A : Eis, A^3=1 → ∀ e : ℕ, A^(e%3)=A^e := by
      intro A ha e
      exact (show A^e=A^(e%3) by
        conv => lhs;rw [←Nat.mod_add_div e 3,pow_add,pow_mul,ha,one_pow,mul_one]).symm
    rw [nineTest,map_mul,map_pow,map_pow,heq _ (char_cube ho n3),heq _ hq3,hχ,
      ←pow_mul,mul_comm ((p-1)/3),pow_mul,←mul_pow,hz,one_pow]

theorem nine_coordinate (hp : p.Prime) (sp : p%3=1) (nc : ∀ x : ZMod p, x^3≠3)
    {n z : ℤ} (e : n-z^3=9*(p:ℤ) ∨ n-z^3= -(9*(p:ℤ)))
    (sol : ∃ x y : ℚ, x^3+y^3=9*(p:ℚ)) {S : Set ℕ}
    (good : ∀ q ∈ S, q.Prime ∧ q≠3 ∧ q≠p ∧ (q%3=2 ∨ ∃ a : ZMod q, a^3=9*p)
      ∧ (∀ u : ZMod p, u^3≠nineTest p q)) :
    ∃ x y : ℚ, x^3+y^3+(z:ℚ)^3=n ∧ x.den=y.den ∧ ¬3∣x.den ∧ ¬3∣y.den ∧
      ∀ q ∈ S, ¬q∣x.den ∧ ¬q∣y.den := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,hm⟩ := minimal (p:=9*p) (by rw [Nat.cast_mul,Nat.cast_ofNat];exact sol)
  have eq := (clear hm).1
  obtain ⟨h3,h3'⟩ := nine_pair sp nc hm
  have ht : ∀ q ∈ S, ¬q∣x.den ∧ ¬q∣y.den := by
    intro q h
    obtain ⟨pr,n,np,c,a⟩ := good q h
    have d : ¬q∣x.den := by
      intro h
      obtain ⟨u,hu⟩ := nine_restriction hp sp nc hm pr n np h c
      exact a u hu
    exact ⟨d,eq ▸ d⟩
  have pair := hm.1
  rw [Nat.cast_mul,Nat.cast_ofNat] at pair
  rcases e with e|e
  · refine ⟨x,y,?_,eq,h3,h3',ht⟩
    have he : (n:ℚ)-z^3=9*p := by exact_mod_cast e
    linear_combination pair-he
  · refine ⟨-x,-y,?_,by simpa using eq,by simpa using h3,by simpa using h3',by simpa using ht⟩
    have he : (n:ℚ)-z^3= -(9*(p:ℚ)) := by exact_mod_cast e
    linear_combination -pair-he

end ThreeCubesResearch.PrimeImage
