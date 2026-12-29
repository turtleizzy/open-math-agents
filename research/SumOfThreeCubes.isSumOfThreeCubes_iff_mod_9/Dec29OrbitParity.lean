import Dec29OrbitLine

/-! Three nonvanishing binary cubics by descent at two. -/
namespace ThreeCubesResearch.FOrbit

open EisensteinResidual QuadraticAlgebra
namespace Line

variable {a b c : Eis} {m L : ℤ}

private def pv (x y b : ℤ) := x^3+y^3-3*x*y^2-b*(3*x*y*(x-y))

private theorem parity {x y b : ℤ} (p : pv x y b=0) : 2∣x ∧ 2∣y := by
  have s : ∀ i j t : ZMod 2, i^3+j^3-3*i*j^2-t*(3*i*j*(i-j))=0 → i=0 ∧ j=0 := by
    decide
  have e := congrArg (fun t : ℤ => (t:ZMod 2)) p
  simp only [pv,Int.cast_sub,Int.cast_pow,Int.cast_add,Int.cast_mul,Int.cast_zero,
    Int.cast_ofNat] at e
  have f := s _ _ _ e
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp f.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).mp f.2⟩

private theorem descent (w : ℕ) {x y b : ℤ} (p : pv x y b=0)
    (e : x.natAbs+y.natAbs=w) : x=0 ∧ y=0 := by
  induction w using Nat.strong_induction_on generalizing x y with
  | h w ih =>
    by_cases v : w=0
    · omega
    obtain ⟨⟨r,rfl⟩,⟨s,rfl⟩⟩ := parity p
    have u : pv r s b=0 := by
      apply mul_left_cancel₀ (show (8:ℤ)≠0 by decide)
      unfold pv at *
      linear_combination p
    have z := ih (r.natAbs+s.natAbs) (by omega) u rfl
    omega

theorem conjugate_ne (ha : 0<a.norm) (k : ℤ) : P a≠k*Y a := by
  intro eqn
  have v : pv a.re a.im k=0 := by
    simp [P,Y,pow_succ] at eqn
    unfold pv
    linear_combination eqn
  obtain ⟨i,j⟩ := descent _ v rfl
  simp [norm_formula,i,j] at ha

theorem constants_ne (ha : 0<a.norm) : P a≠0 ∧ R a≠0 ∧ P a-Y a≠0 := by
  exact ⟨by simpa using conjugate_ne ha 0,sub_ne_zero.mpr (conjugate_ne ha 2),
    sub_ne_zero.mpr (by simpa using conjugate_ne ha 1)⟩

#print axioms constants_ne

end Line

end ThreeCubesResearch.FOrbit
