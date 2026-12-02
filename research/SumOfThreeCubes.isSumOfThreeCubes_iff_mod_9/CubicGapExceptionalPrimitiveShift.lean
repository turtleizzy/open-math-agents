import CubicGapExceptionalBadDirections
import CubicGapExceptionalAuxiliaryLift
import CubicGapExceptionalPrimitiveNorm

/-! Passing from a moving rational point to its unique primitive shift
retains actual solubility of the integral-coefficient conic, and transfers
the nonsquare Pell discriminant. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalPrimitiveShift
open CubicGapExceptionalContraction CubicGapExceptionalAuxiliaryLift
open CubicGapExceptionalParametrization

theorem disc_hom {K : Type*} [CommRing K] (a b c d m x y : K) :
    disc a b c d (m*x) (m*y)=m^2*disc a b c d x y := by dsimp [disc]; ring

theorem square_iff {K : Type*} [Field K] (a b c d m x y : K) (mn : m≠0) :
    IsSquare (disc a b c d (m*x) (m*y)) ↔ IsSquare (disc a b c d x y) := by
  rw [disc_hom]
  constructor
  · rintro ⟨w,h⟩
    refine ⟨w/m,?_⟩
    field_simp
    linear_combination h
  · rintro ⟨w,h⟩
    exact ⟨m*w,by rw [h]; ring⟩

theorem normalize (a b c d k : ℤ) (W : Fin 4→ℚ) (on : move (a:ℚ) b c d k W=0)
    (wn : W 3≠0) (hs : ¬IsSquare (disc (a:ℚ) b c d (W 2) (W 3))) :
    let u := W 2/W 3; let s := u.num; let t := (u.den:ℤ);
    IsCoprime s t ∧ 0<t ∧ (s:ℚ)/t=u ∧ ¬IsSquare (disc a b c d s t) ∧
      ∃ X Y : ℚ, k*polar (a:ℚ) b c d s t X Y=level (a:ℚ) b c d k s t ∧
        X=(t:ℚ)*W 0/W 3 ∧ Y=(t:ℚ)*W 1/W 3 := by
  let u := W 2/W 3
  let s := u.num
  let t := (u.den:ℤ)
  have cp : IsCoprime s t := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast]
    exact u.reduced
  have tp : 0<t := by dsimp [t]; exact_mod_cast u.den_pos
  have frac : (s:ℚ)/t=u := by simpa [s,t] using u.num_div_den
  have tn : (t:ℚ)≠0 := by exact_mod_cast tp.ne'
  let m := (t:ℚ)/W 3
  have mn : m≠0 := div_ne_zero tn wn
  have sf : m*W 2=s := by
    have hh := (div_eq_iff tn).mp frac
    dsimp [m,u] at hh ⊢
    linear_combination -hh
  have tf : m*W 3=t := div_mul_cancel₀ (t:ℚ) wn
  have nsi : ¬IsSquare (disc a b c d s t) := by
    rintro ⟨w,wit⟩
    apply hs
    apply (square_iff _ _ _ _ m _ _ mn).mp
    rw [sf,tf]
    exact ⟨(w:ℚ),by dsimp [disc] at wit ⊢; exact_mod_cast wit⟩
  have eqn := CubicGapExceptionalBadDirections.scale (a:ℚ) b c d k m (W 0) (W 1) (W 2) (W 3)
  change exceptional (a:ℚ) b c d k (W 0) (W 1) (W 2) (W 3)=0 at on
  rw [on,mul_zero,sf,tf] at eqn
  refine ⟨cp,tp,frac,nsi,m*W 0,m*W 1,sub_eq_zero.mp eqn,?_,?_⟩ <;> dsimp [m] <;> ring

#print axioms normalize
end ThreeCubesResearch.CubicGapExceptionalPrimitiveShift
