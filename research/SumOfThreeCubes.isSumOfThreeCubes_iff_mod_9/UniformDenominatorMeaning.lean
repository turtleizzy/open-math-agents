import UniformCenterResidue

/-! Interpreting the projective-coordinate conclusion as a statement about
the least positive common denominator of three rational numbers. -/
namespace ThreeCubesResearch.UniformPrimeProgressions
open CubicPath

theorem rational_denominator {n r : ℤ} {M L : ℕ} (h : Conclusion n M r L) :
    ∃ (p : ℕ) (v : Fin 3 → ℚ), p.Prime ∧ L<p ∧ (p:ZMod M)=r ∧
      v 0^3+v 1^3+v 2^3=(n:ℚ) ∧
      ∀ d : ℤ, (∀ i : Fin 3, ∃ z : ℤ, (d:ℚ)*v i=z) ↔ (p:ℤ)∣d := by
  obtain ⟨p,W,hp,hl,hclass,den,on,unit⟩ := h
  have pn : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  let v : Fin 3 → ℚ := fun i => (W i.castSucc:ℚ)/(p:ℚ)
  refine ⟨p,v,hp,hl,hclass,?_,?_⟩
  · change ((W 0:ℚ)/(p:ℚ))^3+((W 1:ℚ)/(p:ℚ))^3+((W 2:ℚ)/(p:ℚ))^3=(n:ℚ)
    have hz : W 0^3+W 1^3+W 2^3=n*(p:ℤ)^3 := den ▸ on
    have hq := congrArg (Int.castRingHom ℚ) hz
    field_simp
    simpa [mul_comm] using hq
  · intro d
    constructor
    · intro all
      obtain ⟨i,hi⟩ := unit
      obtain ⟨z,hz⟩ := all i
      have hq : (d:ℚ)*(W i.castSucc:ℚ)=(z:ℚ)*(p:ℚ) := by
        change (d:ℚ)*((W i.castSucc:ℚ)/(p:ℚ))=z at hz
        field_simp at hz
        simpa [mul_comm] using hz
      have hZ : d*W i.castSucc=z*(p:ℤ) := by exact_mod_cast hq
      have pr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
      exact (pr.dvd_mul.1 (show (p:ℤ)∣d*W i.castSucc from hZ ▸ dvd_mul_left _ _)).resolve_right hi
    · rintro ⟨q,rfl⟩ i
      refine ⟨q*W i.castSucc,?_⟩
      change (((p:ℤ)*q:ℤ):ℚ)*((W i.castSucc:ℚ)/(p:ℚ))=_
      push_cast
      field_simp

private theorem mod9_necessity (a b c d n : ZMod 9) (hd : d.val%3≠0)
    (h : a^3+b^3+c^3=n*d^3) : n≠4 ∧ n≠5 := by
  have sum : ∀ a b c : ZMod 9, a^3+b^3+c^3≠4 ∧ a^3+b^3+c^3≠5 := by decide +kernel
  have mul : ∀ n d : ZMod 9, d.val%3≠0 → n*d^3≠4 → n*d^3≠5 → n≠4 ∧ n≠5 := by decide +kernel
  exact mul n d hd (h ▸ (sum a b c).1) (h ▸ (sum a b c).2)

theorem admissible_of_large_prime {n r : ℤ} {M L : ℕ} (hL : 3≤L) (h : Conclusion n M r L) :
    ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) := by
  obtain ⟨p,W,hp,hl,_,den,on,_⟩ := h
  have np : ¬3∣p := fun dv => (Nat.ne_of_lt (hL.trans_lt hl)) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 dv)
  have nz : (p:ZMod 9).val%3≠0 := by
    have eq : (p:ZMod 9).val%3=p%3 := by rw [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (by decide : 3∣9)]
    rw [eq]
    exact fun z => np (Nat.dvd_of_mod_eq_zero z)
  have intEq : W 0^3+W 1^3+W 2^3=n*(p:ℤ)^3 := den ▸ on
  have zq := congrArg (Int.castRingHom (ZMod 9)) intEq
  have ne := mod9_necessity (W 0) (W 1) (W 2) p n nz (by simpa using zq)
  rintro (h|h)
  · exact ne.1 (by simpa using (ZMod.intCast_eq_intCast_iff ..).2 h)
  · exact ne.2 (by simpa using (ZMod.intCast_eq_intCast_iff ..).2 h)

#print axioms rational_denominator
#print axioms admissible_of_large_prime
end ThreeCubesResearch.UniformPrimeProgressions
