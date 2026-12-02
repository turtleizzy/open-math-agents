import InertResidual114

/-! Cofactors of every binary residual of a three-cube representation of an
integer congruent to 3 or 6 modulo 9. -/

namespace ThreeCubesResearch.RamifiedResidualCofactors
open CubeFreeResidual

theorem residues {n x y z u : ℤ} {m : ℕ} (hn : n≡3 [ZMOD 9] ∨ n≡6 [ZMOD 9])
    (rep : x^3+y^3+z^3=n) (thue : z^3+(m:ℤ)*u^3=n) :
    ¬3∣x ∧ ¬3∣y ∧ ¬3∣u ∧ ¬(3:ℤ)∣m ∧ (m%9=2 ∨ m%9=7) := by
  let down := ZMod.castHom (show 3∣9 by decide) (ZMod 3)
  have tbl : ∀ m u x y z : ZMod 9, (x^3+y^3+z^3=3 ∨ x^3+y^3+z^3=6) →
      x^3+y^3=m*u^3 → down x≠0 ∧ down y≠0 ∧ down u≠0 ∧ down m≠0 ∧ (m=2 ∨ m=7) := by
    decide +kernel
  have hc : (n:ZMod 9)=3 ∨ (n:ZMod 9)=6 := by
    rcases hn with h|h
    · exact Or.inl (by simpa using (ZMod.intCast_eq_intCast_iff n 3 9).2 h)
    · exact Or.inr (by simpa using (ZMod.intCast_eq_intCast_iff n 6 9).2 h)
  have E : (x:ZMod 9)^3+y^3+z^3=n := by exact_mod_cast congrArg (fun v:ℤ => (v:ZMod 9)) rep
  have P : (x:ZMod 9)^3+y^3=(m:ZMod 9)*(u:ZMod 9)^3 := by
    exact_mod_cast congrArg (fun v:ℤ => (v:ZMod 9)) (show x^3+y^3=(m:ℤ)*u^3 by linear_combination rep-thue)
  obtain ⟨xx,yy,uu,mm,mr⟩ := tbl _ _ _ _ _ (E ▸ hc) P
  simp only [down,map_intCast,map_natCast] at xx yy uu mm
  refine ⟨fun d=>xx ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 d),
    fun d=>yy ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 d),
    fun d=>uu ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 d),
    fun d=>mm ((ZMod.natCast_eq_zero_iff _ 3).2 (by exact_mod_cast d)),?_⟩
  rcases mr with H|H
  · exact Or.inl (by simpa [ZMod.val_natCast,show (2:ZMod 9).val=2 by decide] using congrArg ZMod.val H)
  · exact Or.inr (by simpa [ZMod.val_natCast,show (7:ZMod 9).val=7 by decide] using congrArg ZMod.val H)

theorem prime_cofactor {n x y z u : ℤ} {p : ℕ} (hn : n≡3 [ZMOD 9] ∨ n≡6 [ZMOD 9])
    (rep : x^3+y^3+z^3=n) (thue : z^3+(p:ℤ)*u^3=n) (hp : p.Prime) (big : 2<p) :
    p%9=7 ∧ (z:ZMod p)^3=n := by
  obtain ⟨xx,yy,uu,_,reg⟩ := residues hn rep thue
  have free : CubeFree p := by
    intro q hq div
    have qd : q∣p := dvd_trans (dvd_pow_self q (by decide : 3≠0)) div
    have qp := ((Nat.dvd_prime hp).mp qd).resolve_left hq.ne_one
    subst q
    have bound := Nat.le_of_dvd hp.pos div
    have H : 1<p^2 := one_lt_pow₀ hp.one_lt (by decide)
    have H' := Nat.mul_lt_mul_of_pos_right H hp.pos
    rw [one_mul,←pow_succ] at H'
    exact (not_lt_of_ge bound) H'
  refine ⟨reg.resolve_left ?_,?_⟩
  · intro bad
    have mod3 : p%3=2 := by omega
    have e := InertResidual114.no_three_units (e:=1) hp mod3 (by simpa using (show (2:ℤ)<p by exact_mod_cast big))
      (by simpa using free) x y u xx yy uu
    rw [pow_one] at e; apply e; linear_combination rep-thue
  · have E := congrArg (fun t:ℤ=>(t:ZMod p)) thue
    simpa using E

end ThreeCubesResearch.RamifiedResidualCofactors
