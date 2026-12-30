import Dec30NXResultant
import Dec30NXCorner

/-! Truncating in the second variable gives a polynomial with controlled values on the surface. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace Root.Runge

theorem drop (D : ℕ) (p : ℚ[X]) :
    ∃ T : ℚ[X], ∀ w : ℝ, (∑ j ∈ Finset.range (D+1), (p.coeff j:ℝ)*w^j)=
    ev w p-w^(D+1)*ev w T := by
  let u := ∑ j ∈ Finset.range (D+1), C (p.coeff j)*X^j
  have h : X^(D+1) ∣ p-u := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [coeff_sub,sub_eq_zero]
    unfold u
    simp [finsetSum_coeff,hj]
  obtain ⟨T,ht⟩ := h
  refine ⟨T,fun w => ?_⟩
  have t := congrArg (ev w) ht
  rw [map_sub,map_mul,map_pow,ev_X] at t
  rw [←t,sub_sub_cancel]
  simp [u]

noncomputable def poly (D : ℕ) (P : ℕ → ℚ[X]) (x w : ℝ) :=
    ∑ i ∈ Finset.range 5, (∑ j ∈ Finset.range (D+1), ((P i).coeff j:ℝ)*w^j)*x^i

theorem poly_cut (n Q : ℝ) (D : ℕ) (P : ℕ → ℚ[X]) : Cut n Q (poly D P) := by
  refine Cut.sum (p:=fun i x w =>
    (∑ j ∈ Finset.range (D+1), ((P i).coeff j:ℝ)*w^j)*x^i) _ ?_
  intro i _
  refine Cut.mul ?_ (Cut.first.pow i)
  refine Cut.sum (p:=fun j _ w => ((P i).coeff j:ℝ)*w^j) _ ?_
  intro j _
  exact (Cut.const _).mul (Cut.second.pow j)

theorem poly_origin (D : ℕ) (P : ℕ → ℚ[X]) :
    poly D P 0 0=((P 0).coeff 0 : ℝ) := by
  unfold poly
  rw [Finset.sum_eq_single 0]
  · rw [pow_zero,mul_one,Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [zero_pow hb]
    · simp
  · intro b _ hb
    simp [zero_pow hb]
  · simp

noncomputable def cols (S : ℚ[X]) (M : Bi) (i : ℕ) := S*M.coeff i
noncomputable def tailP (T : ℕ → ℚ[X]) (x w : ℝ) :=
    ∑ i ∈ Finset.range 5, ev w (T i)*x^i

theorem poly_eq (S : ℚ[X]) (D : ℕ) (n Q : ℚ) :
    ∃ T : ℕ → ℚ[X], ∀ x w, F n Q x w=0 →
    poly D (cols S (rem11 n Q)) x w =
    ev w S*G n Q x w^11-w^(D+1)*tailP T x w := by
  choose T hT using fun i => drop D (cols S (rem11 n Q) i)
  refine ⟨T,fun x w h => ?_⟩
  rw [←rem11_value n Q x w h,val_eq _ (rem11_lt n Q)]
  unfold poly tailP
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hT i w,cols,map_mul]
  ring

#print axioms poly_cut
#print axioms poly_origin
#print axioms poly_eq
end Root.Runge

end ThreeCubesResearch.NX
