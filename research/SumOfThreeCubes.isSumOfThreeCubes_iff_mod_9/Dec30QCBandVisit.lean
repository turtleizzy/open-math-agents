import Dec30QCBandUpper

/-! A prime axis inherits the entire affine observable through the square-to-cubic height ratio. -/
namespace ThreeCubesResearch.QC

namespace Band
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter
variable {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem constant_powers (row : Row n T) (g : Growth T C) (hp : p.Prime)
    (hq : 0 < q) (u : Seven.parallel q v (T q))
    (h : ∀ i : ℕ, i < j → cut C p*sz v^3*(p:ℤ)^i < (q:ℤ)^2) :
    dot v (T (q*p^j))=dot v (T q) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,← mul_assoc]
    exact (step row g hq (pow_pos hp.pos _) hp.pos le_rfl
      (by rw [Nat.cast_pow];exact h j (by omega)) u).trans
        (ih fun i hi => h i (by omega))

theorem visit (row : Row n T) (g : Growth T C) (hp : p.Prime)
    (hq : 0 < q) (z : v ≠ 0) (u : Seven.parallel q v (T q)) :
    ∃ j : ℕ, (q:ℤ)^2 ≤ cut C p*sz v^3*(p:ℤ)^j ∧ dot v (T (q*p^j))=dot v (T q) := by
  have k := cut_pos g.pos hp.pos
  have y := sz_pos z
  have e : ∃ j : ℕ, (q:ℤ)^2 ≤ cut C p*sz v^3*(p:ℤ)^j := by
    obtain ⟨j,h⟩ := Rotor.large_power hp ((q:ℤ)^2)
    rw [Nat.cast_pow] at h
    exact ⟨j,h.le.trans (le_mul_of_one_le_left (by positivity)
      (show 0 < cut C p*sz v^3 from by positivity))⟩
  refine ⟨Nat.find e,Nat.find_spec e,constant_powers row g hp hq u ?_⟩
  exact fun i hi => lt_of_not_ge (Nat.find_min e hi)

theorem visit_anchor (row : Row n T) (g : Growth T C) (hp : p.Prime)
    (hq : 0 < q) (z : v ≠ 0) (u : Seven.parallel q v (T q)) (ap : MeshSharp.AtPrime T p D A) :
    ∃ j : ℕ, (q:ℤ)^2 ≤ cut C p*sz v^3*(p:ℤ)^j ∧ (p:ℤ)^j ∣ charge D A v (T q) := by
  obtain ⟨j,e,w⟩ := visit row g hp hq z u
  refine ⟨j,e,?_⟩
  rw [charge,← w,← charge,as_dot,swap_dot]
  exact Seven.dot_dvd v (ap.lift (Rotor.see row) hp _ (Nat.mul_pos hq (pow_pos hp.pos _))
    (dvd_mul_left _ _))

#print axioms visit
#print axioms visit_anchor
end
end Band

end ThreeCubesResearch.QC
