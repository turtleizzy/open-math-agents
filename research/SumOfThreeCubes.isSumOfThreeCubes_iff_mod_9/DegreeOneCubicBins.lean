import DegreeOneCubicIntervals

/-! The root-prime harmonic mass on fixed-width logarithmic intervals, with
integer endpoints and a linear-in-the-number-of-blocks cumulative bound. -/
noncomputable section
namespace ThreeCubesResearch.DegreeOnePrimeEuler
open Finset Filter PrimeDenominatorForms
open scoped Classical Topology

def baseAt (m j i : ℕ) := 2^((m+i)*2^j)
def edge (m j : ℕ) := 2^(m*m*2^j)
def binMass (H : ℕ→ℝ) (m n j i : ℕ) := H ((baseAt m j i)^n)-H ((baseAt m j i)^m)

private theorem cover (H : ℕ→ℝ) (mono : Monotone H) {m n : ℕ} (mn : m < n) (j : ℕ) :
    H (edge m (j+1))-H (edge m j) ≤ ∑ i ∈ range m, binMass H m n j i := by
  have step (i : ℕ) : (baseAt m j (i+1))^m≤(baseAt m j i)^n := by
    simp only [baseAt,←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ = (m*(m+i+1))*2^j := by ring
      _ ≤ ((m+i)*n)*2^j := by
        apply Nat.mul_le_mul_right
        nlinarith [Nat.mul_le_mul_left (m+i) (show m+1≤n from mn)]
      _ = _ := by ring
  have chain (i : ℕ) : H ((baseAt m j i)^m)-H ((baseAt m j 0)^m) ≤
      ∑ k ∈ range i, binMass H m n j k := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ]
      unfold binMass at ih ⊢
      linarith [mono (step i)]
  have lo : (baseAt m j 0)^m=edge m j := by
    simp only [baseAt,edge,add_zero,←pow_mul]; congr 1; ring
  have hi : (baseAt m j m)^m=edge m (j+1) := by
    simp only [baseAt,edge,←pow_mul,pow_succ]; congr 1; ring
  simpa only [lo,hi] using chain m

private theorem total_cover (H : ℕ→ℝ) (mono : Monotone H) {m n : ℕ} (mn : m < n) (J : ℕ) :
    H (edge m J)-H (edge m 0) ≤ ∑ j ∈ range J, ∑ i ∈ range m, binMass H m n j i := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ]
    linarith [cover H mono mn J]

theorem cumulated_bins (a b c d : ℤ) (irr : Irreducible (polynomial a b c d))
    {m n : ℕ} (hm : 0 < m) (mn : m < n) :
    ∃ A D : ℝ, 0 < A ∧ ∀ᶠ J : ℕ in atTop, J*Real.log 2 ≤
      A*(∑ j ∈ range J, ∑ i ∈ range m, binMass (rootSum a b c d) m n j i)+D := by
  obtain ⟨A,D,hA,lower⟩ := all_upper_endpoints a b c d irr
  obtain ⟨L,hL⟩ := eventually_atTop.mp lower
  let H := rootSum a b c d
  let k := Real.log ((m:ℝ)^2 * Real.log 2)
  refine ⟨A,D+A*H (edge m 0)-k,hA,?_⟩
  filter_upwards [eventually_ge_atTop L] with J hJ
  have edgeLe : J≤edge m J := by
    have h := Nat.lt_pow_self (by decide : 1<2) (n:=J)
    have g : 2^J ≤ m*m*2^J := Nat.le_mul_of_pos_left _ (Nat.mul_pos hm hm)
    exact h.le.trans (g.trans (Nat.lt_pow_self (by decide : 1<2) (n:=m*m*2^J)).le)
  have lowerJ := hL (edge m J) (hJ.trans edgeLe)
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have logeq : Real.log (Real.log (edge m J:ℝ)) = J*Real.log 2+k := by
    simp only [edge,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul]
    rw [show ((m:ℝ)*m*2^J)*Real.log 2 = 2^J*((m:ℝ)^2*Real.log 2) by ring,
      Real.log_mul (by positivity) (by positivity),Real.log_pow]
  rw [logeq] at lowerJ
  change J*Real.log 2+k ≤ A*H (edge m J)+D at lowerJ
  have total := mul_le_mul_of_nonneg_left (total_cover H (rootSum_mono ..) mn J) hA.le
  change _≤A*(∑ j ∈ range J, ∑ i ∈ range m, binMass H m n j i)+(D+A*H (edge m 0)-k)
  linarith
#print axioms cumulated_bins
end ThreeCubesResearch.DegreeOnePrimeEuler
