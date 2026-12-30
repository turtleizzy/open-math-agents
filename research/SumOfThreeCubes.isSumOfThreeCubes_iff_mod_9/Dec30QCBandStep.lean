import Dec30QCBandGrowth

/-! Taylor divisibility with an additional multiplier, allowing repeated primes across factors. -/
namespace ThreeCubesResearch.QC

namespace Band
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter
variable {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem pull (row : Row n T) (hq : 0 < q) (hr : 0 < r)
    (u : Seven.parallel q v (T q)) : Seven.parallel (q*r) ((r:ℤ) • v) (T (q*r)) := by
  have d (j : Fin 3) := dvd_neg.mpr
    (row.compatible _ _ hq (Nat.mul_pos hq hr) (dvd_mul_right q r) j)
  simp only [neg_sub] at d
  obtain ⟨x,t⟩ := align u (dvd_refl _) d
  refine ⟨r*x,fun i => ?_⟩
  rw [Nat.cast_mul,mul_comm (q:ℤ),Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sub]
  exact mul_dvd_mul_left _ (t i)

theorem step_gap (g : Growth T C) (hq : 0 < q) (hr : 0 < r)
    (hp : 0 < p) (sm : p ≤ a) (e : cut C a*sz v^3*r < (q:ℤ)^2) :
    18*sz ((r:ℤ) • v)*max (sz (T (q*r))) (sz (T (q*r*p))) < (↑(q*r:ℕ):ℤ)^2 := by
  let R := max (sz (T (q*r))) (sz (T (q*r*p)))
  have b : R^3 ≤ C*(a:ℤ)^4*(↑(q*r:ℕ):ℤ)^4 :=
    g.expand (Nat.mul_pos hq hr) (Nat.le_mul_of_pos_right _ hp) (Nat.mul_le_mul_left _ sm)
  by_contra! bad
  rw [sc_sz,abs_of_pos (show 0 < (r:ℤ) by positivity)] at bad
  have h := pow_le_pow_left₀ (by positivity) bad 3
  have y := sz_nonneg v
  apply h.not_gt
  change (18*((r:ℤ)*sz v)*R)^3 < _
  calc
    _ = (18*((r:ℤ)*sz v))^3*R^3 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)
    _ = cut C a*sz v^3*r*((q:ℤ)^4*r^6) := by unfold cut;push_cast;ring
    _ < (q:ℤ)^2*((q:ℤ)^4*r^6) := mul_lt_mul_of_pos_right e (by positivity)
    _ = _ := by push_cast;ring

theorem step (row : Row n T) (g : Growth T C) (hq : 0 < q) (hr : 0 < r)
    (hp : 0 < p) (sm : p ≤ a) (e : cut C a*sz v^3*r < (q:ℤ)^2)
    (u : Seven.parallel q v (T q)) :
    dot v (T (q*r*p))=dot v (T (q*r)) := by
  have z := Seven.freeze row (Nat.mul_pos hq hr) hp (pull row hq hr u)
    (le_max_left _ _) (le_max_right _ _) (step_gap g hq hr hp sm e)
  rw [swap_dot,MeshContact.dot_scale,swap_dot ((r:ℤ) • v),MeshContact.dot_scale] at z
  exact (swap_dot _ _).trans ((mul_left_cancel₀ (by positivity : (r:ℤ) ≠ 0) z).trans
    (swap_dot _ _))

#print axioms pull
#print axioms step_gap
#print axioms step
end
end Band

end ThreeCubesResearch.QC
