import Dec30QCDnsSelect

/-! Build a reduced slope while retaining both prescribed congruences. -/
namespace ThreeCubesResearch.QC

namespace Dns

open CubicPath PrimeDenominatorForms CubicValueCRT Spl

variable {n i j h k u v w a b c d s t : ℤ} {p M : ℕ}

theorem Mark.numerator (q : Mark n k u v M) (hp : Sft.Pattern n)
    (hn : IsCoprime (M:ℤ) (630*n)) :
    ∃ i : ℤ, 3*i=n*(u^3+n^2*v^3) ∧ i ≡ k [ZMOD (M:ℤ)] ∧
      ∃ b : ℤ, Sft.Admits b n ∧ i ≡ b [ZMOD base n] := by
  obtain ⟨b,r,e,g⟩ := q.start
  have a := norm_congr n q.unit g
  rw [one_pow,←e.eq] at a
  obtain ⟨t,f⟩ := Int.modEq_iff_dvd.mp a
  unfold tight at f
  let i := r-base n*t
  have x : 3*i=n*(u^3+n^2*v^3) := by dsimp only [i]; linear_combination f
  have y : i ≡ k [ZMOD (M:ℤ)] := by
    have w := Int.modEq_iff_dvd.mp q.prescribed
    rw [←x,←mul_sub] at w
    exact Int.modEq_iff_dvd.mpr ((cp_three hn).dvd_of_dvd_mul_left w)
  exact ⟨i,x,y,r,e.all hp,Int.modEq_iff_dvd.mpr ⟨t,by unfold i; ring⟩⟩

theorem Mark.build (q : Mark n k u v M) (nz : n ≠ 0) (hp : Sft.Pattern n)
    (hn : IsCoprime (M:ℤ) (630*n)) (a : w ≡ 1 [ZMOD mesh n M])
    (b : ∃ z : ℤ, w=1+n^2*z^3) (c : IsCoprime (u^3+n^2*v^3) w) :
    ∃ i : ℤ, 3*i=n*(u^3+n^2*v^3) ∧ i ≡ k [ZMOD (M:ℤ)] ∧
      w^3 ≡ 1 [ZMOD (M:ℤ)] ∧ Chosen n i (w^3) := by
  obtain ⟨i,x,y,d⟩ := q.numerator hp hn
  obtain ⟨z,f⟩ := b
  have t : IsCoprime n w := by
    rw [f]
    exact ⟨-n*z^3,1,by ring⟩
  have h : IsCoprime i w := (t.mul_left c).of_isCoprime_of_dvd_left
    (by rw [←x]; exact dvd_mul_left _ _)
  have u₁ := a.pow 3
  rw [one_pow] at u₁
  have g : base n ∣ mesh n M := by
    unfold mesh tight
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact ⟨i,x,y,u₁.of_dvd (dvd_mul_left (M:ℤ) (tight n)),nz,⟨z,by rw [f]⟩,
    ⟨u,v,q.cop,x⟩,h.pow_right,d,u₁.of_dvd g⟩

#print axioms Mark.numerator
#print axioms Mark.build

end Dns

end ThreeCubesResearch.QC
