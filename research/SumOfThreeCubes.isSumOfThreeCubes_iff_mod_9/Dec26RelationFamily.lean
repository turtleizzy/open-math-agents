import Dec26RelationExample

/-! An unbounded extension of the 2135 example. -/
namespace ThreeCubesResearch.InertSymbol
open DyadicNorm NormAtTwo

def family (m k : ℤ) : ℤ := m*(16*m^2+27*k^6)

theorem half (m k : ℤ) :
    (((4*m+3*k^3:ℤ):ℚ)/2)^3+(((4*m-3*k^3:ℤ):ℚ)/2)^3=family m k := by
  unfold family
  push_cast
  ring

theorem cube_product_test {m k : ℤ} {p : ℕ} (hp : p.Prime) (sp : p%3=1)
    (hm : ¬(p:ℤ)∣m) (hd : (p:ℤ)∣family m k) :
    ∃ u : ZMod p, u^3=2*(m:ZMod p)^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have h₂ : (2:ZMod p)≠0 := by
    exact_mod_cast CubicFrobenius.separated (p:=p) (q:=2) (by omega)
  have hv := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd).resolve_left hm
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hv
  push_cast at hh
  exact ⟨-3*(k:ZMod p)^2/2,by
    rw [div_pow,div_eq_iff (pow_ne_zero 3 h₂)]
    linear_combination -hh⟩

theorem family_forced {m : ℕ} {k : ℤ} (im : Inert m) (odd : ¬2∣m)
    (hk : ¬2∣k) (cop : ¬(m:ℤ)∣k)
    {x y : ℚ} (eq : x^3+y^3=family m k) : 2∣x.den ∧ 2∣y.den := by
  have pm := Nat.prime_iff_prime_int.mp im.1
  have mi := im.2
  have mn : (m:ℤ)%3=2 := by omega
  have hd : TwoClass (family m k) := by
    have hm : family m k ≡ 16*(m:ℤ)^3 [ZMOD 9] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-3*m*k^6,by unfold family;ring⟩
    change family m k%9=(16*(m:ℤ)^3)%9 at hm
    have hc := DyadicNorm.cubic m
    unfold TwoClass
    omega
  have od : ¬2∣family m k := by
    have om : ¬(2:ℤ)∣(m:ℤ) := by exact_mod_cast odd
    have ok : ¬2∣k^6 := fun h => hk (Int.prime_two.dvd_of_dvd_pow h)
    intro dv
    have := (Int.prime_two.dvd_or_dvd dv).resolve_left om
    omega
  apply relation (l:=[m,m]) hd od eq
  · intro q hq
    obtain rfl : q=m := by simpa using hq
    refine ⟨im,Or.inr (persists_of_small im.1 (dvd_mul_right _ _) ?_)⟩
    intro h
    obtain ⟨s,hs⟩ := h
    have hx : 16*(q:ℤ)^2+27*k^6=(q:ℤ)^2*s := by
      apply mul_left_cancel₀ pm.ne_zero
      unfold family at hs
      linear_combination hs
    have hqk : (q:ℤ)∣3^3*k^6 := by
      refine ⟨(q:ℤ)*(s-16),?_⟩
      linear_combination hx
    have ht : ¬(q:ℤ)∣3 := by
      intro dv
      have ne := (Nat.prime_dvd_prime_iff_eq im.1 Nat.prime_three).mp
        (show q∣3 by exact_mod_cast dv)
      omega
    exact cop (pm.dvd_of_dvd_pow ((pm.dvd_or_dvd hqk).resolve_left
      (fun h => ht (pm.dvd_of_dvd_pow h))))
  · intro p hp sp dv
    have hn : ¬(p:ℤ)∣(m:ℤ) := by
      intro h
      have e := (Nat.prime_dvd_prime_iff_eq hp im.1).mp (Int.ofNat_dvd.mp h)
      omega
    simpa [sq] using cube_product_test hp sp hn dv

end ThreeCubesResearch.InertSymbol
