import Dec26Image63Local
import Dec26Image63Supplement

/-! Simultaneous denominator restrictions on a prime Fermat residual.
The rational solubility input is explicit. -/
namespace ThreeCubesResearch.PrimeImage
open EisensteinResidual DyadicNorm CubicJacobi CubicFrobenius

variable {p : ℕ} (hp : p.Prime) (hp7 : p%9=7)
include hp hp7

theorem least_restrictions {x y : ℚ} (hm : MinimalPair p x y) :
    x.den=y.den ∧
    (2∣x.den ↔ ∃ u : ZMod p, u^3=2) ∧
    (9∣x.den → ∃ u : ZMod p, u^3=3) ∧
    ∀ q : ℕ, q.Prime → q≠3 → q≠p → q∣x.den →
      (q%3=2 ∨ ∃ a : ZMod q, a^3=p) → ∃ u : ZMod p, u^3=q := by
  let : Fact p.Prime := ⟨hp⟩
  have sp : p%3=1 := by omega
  have dv : 3 ∣ Fintype.card (ZMod p)-1 := by rw [ZMod.card];omega
  obtain ⟨χ,ho⟩ := MulChar.exists_mulChar_orderOf (ZMod p) dv primitive_root
  have ne : χ^3=1 := ho ▸ pow_orderOf_eq_one χ
  have hi := im_three ne dv
  have hn := norm_sum ho
  obtain ⟨eq,ht,he⟩ := clear hm
  have pr := Nat.prime_iff_prime_int.mp hp
  obtain ⟨C,hc⟩ := mark_exists pr (by omega) (show TwoClass (p:ℤ) by unfold TwoClass;omega) ht he
  obtain ⟨B,hB⟩ := mark_factor pr hc hn hi
  have aux : ∀ q : ℕ, q.Prime → q≠3 → q≠p → q∣x.den →
      (q%3=2 ∨ ∃ a : ZMod q, a^3=p) → ∃ u : ZMod p, u^3=q := by
    intro q hq n3 np d h
    let : Fact q.Prime := ⟨hq⟩
    apply (kernel_iff ho (separated np.symm)).mp
    have dq : (q:ℤ)∣(x.den:ℤ) := by exact_mod_cast d
    by_cases iq : q%3=2
    · exact inert_mark ho np.symm iq hc dq hB
    have sq : q%3=1 := by
      have hh := hq.eq_two_or_odd
      have nn : ¬3∣q := by rw [Nat.prime_dvd_prime_iff_eq Nat.prime_three hq];omega
      omega
    exact split_mark ho np.symm sq hc dq (fun _ => h.resolve_left iq) hB
  refine ⟨eq,⟨?_,?_⟩,?_,aux⟩
  · intro h
    simpa using aux 2 Nat.prime_two (by decide) (by omega) h (Or.inl rfl)
  · intro h
    exact (min_iff hp hp7 hm).1.mpr (principal_of_cube p hp sp h)
  · intro h
    have hχ := (supplement ho sp).mp ((primary_minimal hp hp7 hm hn hi).2 h)
    have n3 : (3:ZMod p)≠0 := by
      exact_mod_cast (show ((3:ℕ):ZMod p)≠0 by
        rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hp Nat.prime_three];omega)
    exact (kernel_iff ho n3).mp hχ

theorem least_pair {x y : ℚ} (hm : MinimalPair p x y)
    (n3 : ∀ a : ZMod p, a^3≠3) {S : Set ℕ}
    (good : ∀ q ∈ S, q.Prime ∧ q≠3 ∧ q≠p ∧ (q%3=2 ∨ ∃ a : ZMod q, a^3=p)
       ∧ (∀ u : ZMod p, u^3≠q)) :
    ¬9∣x.den ∧ ¬9∣y.den ∧ ∀ q ∈ S, ¬q∣x.den ∧ ¬q∣y.den := by
  obtain ⟨e,_,h3,hq⟩ := least_restrictions hp hp7 hm
  have H : ¬9∣x.den := by intro h;obtain ⟨a,ha⟩ := h3 h;exact n3 a ha
  refine ⟨H,e ▸ H,?_⟩
  intro q h
  obtain ⟨pr,n,np,c,a⟩ := good q h
  have d : ¬q∣x.den := by intro h;obtain ⟨u,hu⟩ := hq q pr n np h c;exact a u hu
  exact ⟨d,e ▸ d⟩

theorem signed_coordinate {n z : ℤ} (e : n-z^3=p ∨ n-z^3= -(p:ℤ))
    (sol : ∃ x y : ℚ, x^3+y^3=(p:ℚ)) (n3 : ∀ a : ZMod p, a^3≠3) {S : Set ℕ}
    (good : ∀ q ∈ S, q.Prime ∧ q≠3 ∧ q≠p ∧ (q%3=2 ∨ ∃ a : ZMod q, a^3=p)
       ∧ (∀ u : ZMod p, u^3≠q)) :
    ∃ x y : ℚ, x^3+y^3+(z:ℚ)^3=n ∧ x.den=y.den ∧ ¬9∣x.den ∧ ¬9∣y.den ∧
      ∀ q ∈ S, ¬q∣x.den ∧ ¬q∣y.den := by
  obtain ⟨x,y,hm⟩ := minimal sol
  have ht := least_pair hp hp7 hm n3 good
  have eq := (clear hm).1
  rcases e with e|e
  · refine ⟨x,y,?_,eq,ht⟩
    have he : (n:ℚ)-z^3=p := by exact_mod_cast e
    linear_combination hm.1-he
  · refine ⟨-x,-y,?_,by simpa using eq,by simpa using ht⟩
    have he : (n:ℚ)-z^3= -(p:ℚ) := by exact_mod_cast e
    linear_combination -hm.1-he

end ThreeCubesResearch.PrimeImage
