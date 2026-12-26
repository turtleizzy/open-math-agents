import Dec26Image63Rotated

/-! Simultaneous exclusions for two-prime residuals of class eight.
When ℓ≡5 modulo nine one can remove the orientation ambiguity using ℓ.
In particular the restriction on each q is a *single* cubic test. -/
namespace ThreeCubesResearch.PrimeImage
open EisensteinResidual CubicJacobi CubicFrobenius

variable {ℓ p q : ℕ}

theorem exponent_eight (h : q%9=5) : root^exponent q*root=1 := by
  rw [←pow_succ,primitive_root.pow_eq_one_iff_dvd]
  have e : q^2%9=7 := by rw [sq,Nat.mul_mod,h]
  unfold exponent
  omega

theorem root_iff (hq : q.Prime) (h : q≠3) :
    root^exponent q=1 ↔ q%9=1 ∨ q%9=8 := by
  have nd : ¬3∣q := by rw [Nat.prime_dvd_prime_iff_eq Nat.prime_three hq];omega
  by_cases iq : q%3=2
  · rw [root_exponent iq];omega
  have hs : q%3=1 := by omega
  have hd := split_div hs
  rw [primitive_root.pow_eq_one_iff_dvd]
  omega

theorem oriented (hl : ℓ.Prime) (hp : p.Prime) (il : ℓ%3=2) (sp : p%3=1)
    (al : ℓ%9≠8) (hd : ((ℓ:ℤ)*p)%9=8) (nc : ∀ x : ZMod p, x^3≠ℓ)
    {x y : ℚ} (hm : MinimalPair (ℓ*p) x y) :
    x.den=y.den ∧ ¬3∣x.den ∧
    ∃ χ : MulChar (ZMod p) Eis, orderOf χ=3 ∧ root^exponent ℓ * χ ℓ = 1 ∧
      ∀ q : ℕ, q.Prime → q≠3 → q≠p → q∣x.den →
        (q%3=2 ∨ ∃ a : ZMod q, a^3=ℓ*p) → root^exponent q * χ q = 1 := by
  let : Fact ℓ.Prime := ⟨hl⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨eq,ht,he⟩ := clear hm
  rw [Nat.cast_mul] at ht he
  obtain ⟨C,B,χ,hc,ho,hB⟩ := twist_exists il sp al hd nc ht he
  refine ⟨eq,(product_den_three il sp nc hm).1,χ,ho,
    inert_twist ho (by omega : p≠ℓ) il hc (Or.inr rfl) hB,?_⟩
  intro q hq n3 np d h
  let : Fact q.Prime := ⟨hq⟩
  have dq : (q:ℤ)∣(x.den:ℤ) := by exact_mod_cast d
  by_cases iq : q%3=2
  · exact inert_twist ho np.symm iq hc (Or.inl dq) hB
  have sq : q%3=1 := by
    have nn : ¬3∣q := by rw [Nat.prime_dvd_prime_iff_eq Nat.prime_three hq];omega
    omega
  exact split_twist ho np.symm sq hc dq (fun _ => h.resolve_left iq) hB

variable (hl : ℓ.Prime) (hp : p.Prime) (hl5 : ℓ%9=5) (hp7 : p%9=7)
variable (nc : ∀ x : ZMod p, x^3≠ℓ)
include hl hp hl5 hp7 nc

theorem two_prime_restrictions {x y : ℚ} (hm : MinimalPair (ℓ*p) x y) :
    x.den=y.den ∧ ¬3∣x.den ∧
    ∀ q : ℕ, q.Prime → q≠3 → q≠p → q∣x.den →
      (q%3=2 ∨ ∃ a : ZMod q, a^3=ℓ*p) →
      (∃ u : ZMod p, u^3=(ℓ:ZMod p)^(exponent q%3)*q) ∧
      ((∃ u : ZMod p, u^3=q) ↔ q%9=1 ∨ q%9=8) := by
  let : Fact ℓ.Prime := ⟨hl⟩
  let : Fact p.Prime := ⟨hp⟩
  have hd : ((ℓ:ℤ)*p)%9=8 := by rw [Int.mul_emod]; exact_mod_cast
    (show (ℓ%9*(p%9))%9=8 by rw [hl5,hp7])
  obtain ⟨eq,n3,χ,ho,hχ,hq⟩ := oriented hl hp (by omega) (by omega) (by omega) hd nc hm
  have hℓ : χ ℓ=root := mul_left_cancel₀ (pow_ne_zero _ (primitive_root.ne_zero (by decide)))
    (hχ.trans (exponent_eight hl5).symm)
  refine ⟨eq,n3,?_⟩
  intro q hq' nq np d h
  let : Fact q.Prime := ⟨hq'⟩
  have ht := hq q hq' nq np d h
  have n := separated np.symm
  constructor
  · apply (kernel_iff ho (mul_ne_zero (pow_ne_zero _ (separated (by omega : p≠ℓ))) n)).mp
    rw [map_mul,map_pow,hℓ,primitive_root.eq_orderOf,pow_mod_orderOf]
    exact ht
  rw [←kernel_iff ho n,←root_iff hq' nq]
  constructor
  · intro he;rwa [he,mul_one] at ht
  · intro he;rwa [he,one_mul] at ht

theorem two_prime_coordinate {n z : ℤ}
    (e : n-z^3=(ℓ:ℤ)*p ∨ n-z^3= -((ℓ:ℤ)*p))
    (sol : ∃ x y : ℚ, x^3+y^3=(ℓ:ℚ)*p) {S : Set ℕ}
    (good : ∀ q ∈ S, q.Prime ∧ q≠3 ∧ q≠p ∧ (q%3=2 ∨ ∃ a : ZMod q, a^3=ℓ*p)
       ∧ (∀ u : ZMod p, u^3≠(ℓ:ZMod p)^(exponent q%3)*q)) :
    ∃ x y : ℚ, x^3+y^3+(z:ℚ)^3=n ∧ x.den=y.den ∧ ¬3∣x.den ∧ ¬3∣y.den ∧
      ∀ q ∈ S, ¬q∣x.den ∧ ¬q∣y.den := by
  obtain ⟨x,y,hm⟩ := minimal (p:=ℓ*p) (by rw [Nat.cast_mul];exact sol)
  obtain ⟨eq,h3,hq⟩ := two_prime_restrictions hl hp hl5 hp7 nc hm
  have ht : ∀ q ∈ S, ¬q∣x.den ∧ ¬q∣y.den := by
    intro q h
    obtain ⟨pr,n,np,c,a⟩ := good q h
    have d : ¬q∣x.den := by
      intro h
      obtain ⟨u,hu⟩ := (hq q pr n np h c).1
      exact a u hu
    exact ⟨d,eq ▸ d⟩
  have h3' : ¬3∣y.den := eq ▸ h3
  have pair := hm.1
  rw [Nat.cast_mul] at pair
  rcases e with e|e
  · refine ⟨x,y,?_,eq,h3,h3',ht⟩
    have he : (n:ℚ)-z^3=ℓ*p := by exact_mod_cast e
    linear_combination pair-he
  · refine ⟨-x,-y,?_,by simpa using eq,by simpa using h3,by simpa using h3',by simpa using ht⟩
    have he : (n:ℚ)-z^3= -((ℓ:ℚ)*p) := by exact_mod_cast e
    linear_combination -pair-he

end ThreeCubesResearch.PrimeImage
