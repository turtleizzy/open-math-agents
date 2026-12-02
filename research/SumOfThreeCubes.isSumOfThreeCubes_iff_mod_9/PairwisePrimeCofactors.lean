import PairwisePrimeCofactorSeed

/-! Unbounded prime cofactors in every reduced progression having an integral
three-cube representation with all three pairs coprime. -/
namespace ThreeCubesResearch.PairwisePrimeCofactors

open PrimeDenominatorClasses PairwisePrimeCofactorCore PairwisePrimeCofactorSeed

private theorem no_repeat {a b k : ℤ} (cop : IsCoprime a b)
    (e : a^3+a^3+b^3=114*k) : False := by
  have small : ∀ x y : ZMod 19, x^3+x^3+y^3=0 → x=0 ∧ y=0 := by decide +kernel
  have q := congrArg (Int.castRingHom (ZMod 19)) e
  simp only [map_add,map_pow,map_mul,Int.coe_castRingHom,Int.cast_ofNat] at q
  rw [show (114:ZMod 19)=0 by decide,zero_mul] at q
  obtain ⟨x,y⟩ := small _ _ q
  have un := cop.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd a 19).1 x)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd b 19).1 y)
  exact (by decide : ¬IsUnit (19:ℤ)) un

/-- The sole analytic input is Heath-Brown and Moroz's translated binary
cubic prime-values theorem. -/
theorem all_progressions (pv : TranslatedPrimeValues) (M : ℕ) (hm : M≠0)
    (r : ℤ) (hr : IsCoprime (M:ℤ) r) (L : ℕ) :
    ∃ (p : ℕ) (x y z : ℤ), p.Prime ∧ max 114 L<p ∧ (p:ZMod M)=r ∧
      x^3+y^3+z^3=114*p ∧ IsCoprime x y ∧ IsCoprime x z ∧ IsCoprime y z ∧
      x≠y ∧ x≠z ∧ y≠z := by
  obtain ⟨s,cs,sr⟩ := PrimitiveCubicValues.unit_lift (N:=114*M) (mul_ne_zero (by decide) hm)
    (dvd_mul_left M 114) hr
  have hs : IsCoprime ((114:ℤ)*M) s := by exact_mod_cast cs
  have hs3 : ¬(3:ℤ)∣s := by
    intro h
    exact (by decide : ¬IsUnit (3:ℤ)) (hs.isUnit_of_dvd'
      (dvd_mul_of_dvd_left (by decide : (3:ℤ)∣114) M) h)
  let K := 114*114*M
  obtain ⟨a,b,c,ha,hb,hc,eq,base⟩ := positive_seed s hs3 K (mul_ne_zero (by decide) hm)
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.1 eq
  let g : ℤ := s+114*M*w
  have val : a^3+b^3+c^3=114*g := by dsimp [K] at hw;dsimp [g];linear_combination hw
  have cg : IsCoprime ((114:ℤ)*M) g :=
    CubicValueCRT.transfer_coprime hs ⟨-w,by dsimp [g];ring⟩
  have base' (q : ℕ) (hq : q.Prime) (hd : q∣114*M) : AtPrime q a b c :=
    base q hq (hd.trans ⟨114,by dsimp [K];ring⟩)
  obtain ⟨p,x,y,z,hp,bound,prog,e,xy,xz,yz⟩ := from_seed pv hm ha hb hc val cg base' L
  have modg : g≡s [ZMOD (M:ℤ)] := Int.modEq_iff_dvd.2 ⟨-114*w,by dsimp [g];ring⟩
  refine ⟨p,x,y,z,hp,bound,prog.trans ((ZMod.intCast_eq_intCast_iff ..).2 (modg.trans sr)),
    e,xy,xz,yz,?_,?_,?_⟩
  · rintro rfl; exact no_repeat xz e
  · rintro rfl; exact no_repeat (k:=(p:ℤ)) xy (by linear_combination e)
  · rintro rfl; exact no_repeat (k:=(p:ℤ)) xy.symm (by linear_combination e)

/-- A small prime congruent to one modulo 114 and its pairwise coprime triple. -/
theorem example_4561 : Nat.Prime 4561 ∧ (4561:ZMod 114)=1 ∧
    (23:ℤ)^3+83^3+(-40)^3=114*4561 ∧
    IsCoprime (23:ℤ) 83 ∧ IsCoprime (23:ℤ) (-40) ∧ IsCoprime (83:ℤ) (-40) := by
  norm_num [Int.isCoprime_iff_gcd_eq_one]
  decide

#print axioms all_progressions
#print axioms example_4561
end ThreeCubesResearch.PairwisePrimeCofactors
