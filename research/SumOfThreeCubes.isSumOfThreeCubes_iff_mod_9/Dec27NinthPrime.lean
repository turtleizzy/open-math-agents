import Dec27NinthField

/-! Denominator primes for which the numerator coordinates are a geometric progression. -/
namespace ThreeCubesResearch.Ninth
open SumOfThreeCubes

variable {n d x y z : ℤ}

def gap (x y z : ℤ) := y^2-x*z

structure Source (n d x y z : ℤ) : Prop where
  pos : 0<d
  level : x^3+y^3+z^3=n*d^3
  prim : ∀ p : ℕ, p.Prime → (p:ℤ)∣d → (p:ℤ)∣x → (p:ℤ)∣y → (p:ℤ)∣z → False

theorem no_three (h : Source n d x y z) (hd : 3∣d) (hc : 3∣gap x y z) : False := by
  have tab : ∀ a b c : ZMod 9, a^3+b^3+c^3=0 → 3*(b^2-a*c)=0 →
      3*a=0 ∧ 3*b=0 ∧ 3*c=0 := by decide +kernel
  have hf : (9:ℤ)∣x^3+y^3+z^3 := by
    obtain ⟨m,hm⟩ := hd
    exact ⟨3*n*m^3,by rw [h.level,hm];ring⟩
  have ht : (9:ℤ)∣3*(y^2-x*z) := mul_dvd_mul (dvd_refl (3:ℤ)) hc
  have g := tab x y z (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr hf)
    (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr ht)
  have lift (a : ℤ) (e : 3*(a:ZMod 9)=0) : 3∣a := by
    have : (9:ℤ)∣3*a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast;exact e)
    omega
  exact h.prim 3 Nat.prime_three hd (lift _ g.1) (lift _ g.2.1) (lift _ g.2.2)

theorem Source.at_prime (h : Source n d x y z) {p : ℕ} (hp : p.Prime)
    (hd : (p:ℤ)∣d) (hc : (p:ℤ)∣gap x y z) : p%9=1 := by
  let : Fact p.Prime := ⟨hp⟩
  have e : (3:ZMod p) ≠ 0 := by
    intro e
    have v := (CharP.cast_eq_zero_iff (ZMod p) p 3).mp e
    have u := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp v
    subst p
    exact no_three h hd hc
  have hf : (p:ℤ)∣x^3+y^3+z^3 := by
    rw [h.level]
    exact dvd_mul_of_dvd_right (hd.trans (dvd_pow_self _ (by decide : 3≠0))) _
  have g : (y:ZMod p)^2=x*z := sub_eq_zero.mp (by
    unfold gap at hc
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hc)
  have f : (x:ZMod p)^3+y^3+z^3=0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hf
  have a := split e f g (by
    rintro ⟨hx,hy,hz⟩
    exact h.prim p hp hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hx)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hy)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz))
  have := hp.pos
  omega

#print axioms Source.at_prime

end ThreeCubesResearch.Ninth
