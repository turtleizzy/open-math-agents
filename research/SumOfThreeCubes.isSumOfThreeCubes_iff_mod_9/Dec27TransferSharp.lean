import Dec27TransferReserve
import Dec27CRSharp

/-! Choosing the marked residual with exact multiplicities. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P M : ℕ} {b D W Y : ℤ}

theorem sharp_input (r : Range b P M) (h : Level b) (hd : Good b P D)
    (L : ℤ) : ∃ Y W : ℤ, L<Y ∧ Input b Y P ∧ Y^3-b=D*W ∧
    W ≡ 1 [ZMOD D] ∧ IsCoprime D W ∧ Good b P W := by
  obtain ⟨Y,W,hy,h3,_,_,_,hb,h7,h9,he,hc,hp⟩ :=
    CRSplit.Full.sharp_class (hd.plan r) 1 P (max L |b|)
  have hL := lt_of_le_of_lt (le_max_left _ _) hy
  have hY := lt_of_le_of_lt (le_max_right _ _) hy
  have y0 := lt_of_le_of_lt (abs_nonneg _) hY
  have y3 : Y≤Y^3 := by nlinarith [mul_nonneg (show 0≤Y^2-1 by nlinarith) y0.le]
  rw [Int.natAbs_of_nonneg hd.pos.le] at he hc
  have g : Good b P (Y^3-b) := by
    refine ⟨by linarith [le_abs_self b],?_⟩
    intro p pn pd
    obtain ⟨sp,gt⟩ := hp p pn pd
    have gt' : P<p := gt.elim id (fun e => (hd.prime p pn (Int.natCast_dvd.mpr e)).1)
    exact ⟨gt',sp,r.large gt',Y,pd⟩
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp hc
  have cp : IsCoprime D W := ⟨a,1,by linarith⟩
  exact ⟨Y,W,hL,⟨h,g,h3,hb,h7,h9⟩,he,hc,cp,g.quotient hd.pos he⟩

#print axioms sharp_input

theorem Reserve.correct {N : ℕ} {K : ℤ} {A B : Eis}
    (s : Reserve b P M K) (r : Range b P N) (dv : M∣N)
    (ha : Good b P A.norm) (hb : Good b P B.norm) :
    ∃ U : Eis, ∃ d : ℤ, K=U.norm*d ∧ IsCoprime U.norm d ∧
      Primitive U ∧ Good b P U.norm ∧ Rel M (A*U) B := by
  obtain ⟨V,hv,he⟩ := inverse r ha
  obtain ⟨U,d,hk,hc,pu,hu,ht⟩ := s.covers (V*B) (by rw [map_mul];exact hv.mul hb)
  refine ⟨U,d,hk,hc,pu,hu,((Rel.refl A).mul ht).trans ?_⟩
  rw [←mul_assoc]
  simpa using (he.of_dvd (by exact_mod_cast dv : (M:ℤ)∣N)).mul (Rel.refl B)

#print axioms Reserve.correct

end ThreeCubesResearch.ResidualTransfer
