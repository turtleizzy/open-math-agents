import Dec28MarkedFree

/-! At two the cubic norm has even imaginary coordinate if the level is even. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

theorem cube_im_even (X : Eis) : 2∣(X^3).im := by
  have e : (X^3).im=3*X.re^2*X.im-3*X.re*X.im^2 := by
    simp [pow_succ]
    ring
  rw [e,show (2:ℤ)=((2:ℕ):ℤ) by rfl,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact (show ∀ a b : ZMod 2, 3*a^2*b-3*a*b^2=0 by decide +kernel) _ _

theorem norm_im_even {n : ℤ} (h : 2∣n) (P : Vec Eis) :
    2∣(N (n:Eis) P).im := by
  let E := P.s^3+(n:Eis)*P.t^3-3*P.r*P.s*P.t
  have e : N (n:Eis) P=P.r^3+(n:Eis)*E := by unfold N E;ring
  rw [e,im_add]
  exact dvd_add (cube_im_even _) (by simpa using dvd_mul_of_dvd_left h E.im)

theorem unit_two {V : Eis} (hi : 2∣V.im) (ho : ¬2∣V.norm) :
    Rel 2 1 V := by
  have ne : ¬2∣V.re := by
    intro h
    apply ho
    rw [norm_formula]
    exact dvd_add (dvd_sub (dvd_pow h (by decide)) (dvd_mul_of_dvd_left h _))
      (dvd_pow hi (by decide))
  constructor
  · change (1:ℤ) ≡ V.re [ZMOD 2]
    unfold Int.ModEq
    omega
  exact Int.modEq_iff_dvd.mpr (by simpa using hi)

variable {n k C D t Y d : ℤ} {P M : ℕ} {U : Vec ℤ}

theorem Seed.digits (s : Seed n P k C D U) (h : BaseResidue n P t)
    (w : Row n C D (A n C D*t) Y d 1 (single n C D t U) U) :
    ∀ p : ℕ, p.Prime → p≤P → Rel (ResidualTransfer.digits p) 1 (single n C D t U) := by
  intro p hp le
  by_cases gt : 2<p
  · exact single_mark _ _ _ _ (h.vanish p hp gt le)
  have : p=2 := by have := hp.two_le;omega
  subst p
  change Rel 2 1 _
  by_cases hn : 2∣n
  · apply unit_two (norm_im_even hn _)
    intro e
    apply s.avoid_two h (w.plain s.data.anonzero)
    rw [w.eq,one_mul]
    exact dvd_mul_of_dvd_right e _
  exact single_mark _ _ _ _ (by have := h.parity;unfold Int.ModEq at this;omega)

#print axioms Seed.digits

end ThreeCubesResearch.CubicBalance
