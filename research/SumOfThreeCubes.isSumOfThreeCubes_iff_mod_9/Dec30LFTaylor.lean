import Dec30LFConverse
import Dec30LCCriterion

/-! The cubic correction at every positive modulus reduces to the scalar phase test on the carry. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

def linear (q : ℕ) (X : Vec) : Point q := fun i => 3*(X i:ZMod q)^2
def carry (n : ℤ) (q : ℕ) (X : Vec) : ZMod q := ((n-cube X)/(q:ℤ):ℤ)

omit [NeZero q] in
theorem pair_linear (q : ℕ) (X W : Vec) :
    pair (linear q X) (fun i => W i) = ((3*polar W X:ℤ):ZMod q) := by
  simp only [pair,linear,Fin.sum_univ_three,polar]
  push_cast
  ring

theorem carry_iff (s : (q:ℤ) ∣ n-cube X) (W : Vec) :
    pair (linear q X) (fun i => W i) = carry n q X ↔
    (q:ℤ)^2 ∣ cube (X+(q:ℤ) • W)-n := by
  have h : 0 < q := NeZero.pos q
  have e : cube (X+(q:ℤ) • W)-n =
      (q:ℤ)*(3*polar W X-(n-cube X)/q)+(q:ℤ)^2*(3*polar X W+q*cube W) := by
    rw [mul_sub (q:ℤ),Int.mul_ediv_cancel' s]
    linear_combination taylor X W (q:ℤ)
  rw [pair_linear,carry,←sub_eq_zero,←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd,
    e,dvd_add_left (dvd_mul_right _ _),sq,mul_dvd_mul_iff_left (by positivity : (q:ℤ) ≠ 0)]

theorem carry_lift (s : (q:ℤ) ∣ n-cube X) (p : 0 < r) (h : Arc r (linear q X) (carry n q X)) :
    ∃ W : Vec, r*sz W < q ∧ (q:ℤ)^2 ∣ cube (X+(q:ℤ) • W)-n := by
  obtain ⟨W,k,l⟩ := h.lift p
  obtain ⟨i,e⟩ := max_coord W
  exact ⟨W,by rw [←e];exact k i,(carry_iff s W).mp l⟩

theorem arc_of_correction (s : (q:ℤ) ∣ n-cube X)
    (p : 0 < r) (t : 24*r*sz W ≤ q)
    (e : (q:ℤ)^2 ∣ cube (X+(q:ℤ) • W)-n) : Arc r (linear q X) (carry n q X) := by
  apply arc_of_short ((carry_iff s W).mpr e)
  intro i
  exact (mul_le_mul_of_nonneg_left ((centered_le _ (W i) rfl).trans
    (coord _ _)) (by positivity)).trans t

#print axioms carry_iff
#print axioms carry_lift
#print axioms arc_of_correction

end
end ThreeCubesResearch.LF
