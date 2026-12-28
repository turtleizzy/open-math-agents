import Dec28MarkedCross

/-! The special digits at three and seven of an integral base. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid CRSplit ResidualTransfer

variable {n k C D Y : ℤ} {P : ℕ} {U : Vec ℤ}

theorem Cross.ramified (s : Seed n P k C D U) (c : Cross n k Y 27) :
    Y ≡ n+1 [ZMOD 3] ∧ (9∣n → (Y^3-n)%27=1) := by
  have cp : IsCoprime 9 (k^3-n) := by
    simpa using s.chart.split.three.symm.pow_left (m:=2)
  have e : 4*Y ≡ k [ZMOD 9] := by
    apply cancel_mod cp
    rw [show (k^3-n)*(4*Y)=rawD n k*Y by unfold rawD;ring]
    apply (Int.ModEq.of_dvd (by decide : (9:ℤ)∣27) c).trans
    exact Int.modEq_iff_dvd.mpr ⟨-n*k,by unfold rawC;ring⟩
  constructor
  · have f := s.safe.mark.three
    unfold Int.ModEq at *
    omega
  intro d
  have f := e.trans (s.safe.mark.nine d)
  obtain ⟨w,hw⟩ := d
  have hy : Y ≡ 1+3*w [ZMOD 9] := by unfold Int.ModEq at f ⊢;omega
  have hu : Y^3-n ≡ 1 [ZMOD 27] :=
    ((cube27 hy).sub_right n).trans (Int.modEq_iff_dvd.mpr
      ⟨-w^2-w^3,by rw [hw];ring⟩)
  exact hu

private theorem small7 : ∀ b y : ZMod 7, let x := Full.base7 b
    4*(x^3-b)*y=x^4+8*b*x → y^3-b≠0 ∧ y^3-b≠3 ∧ y^3-b≠4 := by decide +kernel

theorem Cross.seven (h : SafeRow n P k) (c : Cross n k Y 7) :
    Full.GoodSeven n Y := by
  have e : 4*((k:ZMod 7)^3-n)*Y=k^4+8*n*(k:ZMod 7) := by
    have g := (ZMod.intCast_eq_intCast_iff _ _ 7).mpr (show rawD n k*Y ≡ rawC n k
      [ZMOD ((7:ℕ):ℤ)] from c)
    unfold rawD rawC at g
    push_cast at g
    exact g
  rw [h.mark.seven] at e
  obtain ⟨a,b,c⟩ := small7 n Y e
  have u (z : ℤ) (q : (Y:ZMod 7)^3-n ≠ z) : ¬Y^3-n ≡ z [ZMOD 7] := by
    intro r
    exact q (by simpa using (ZMod.intCast_eq_intCast_iff _ _ 7).mpr r)
  exact ⟨u 0 (by simpa using a),u 3 (by simpa using b),u 4 (by simpa using c)⟩

#print axioms Cross.ramified
#print axioms Cross.seven

end ThreeCubesResearch.CubicBalance
