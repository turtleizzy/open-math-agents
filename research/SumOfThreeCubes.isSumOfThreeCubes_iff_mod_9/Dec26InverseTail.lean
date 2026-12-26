import Dec26InverseEuler

/-! A quantitative positivity criterion for truncated Dirichlet sums, by
multiplying by the square of a finite inverse root. -/

namespace ThreeCubesResearch.InverseSquare
open Finset ArithmeticFunction
noncomputable section

def firstSum (Y : ℕ) (f : ArithmeticFunction ℝ) := ∑ n ∈ Icc 1 Y, f n

lemma expand (Y : ℕ) (f g : ArithmeticFunction ℝ) (w : ℕ → ℝ) :
    ∑ n ∈ Icc 1 Y, w n * (f*g) n =
    ∑ d ∈ Icc 1 Y, ∑ e ∈ Icc 1 Y, if d*e ≤ Y then w (d*e) * (f d * g e) else 0 := by
  let s := Icc 1 Y
  let B := s ×ˢ s
  let m : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  let u : ℕ × ℕ → ℝ := fun p => w (m p) * (f p.1 * g p.2)
  have h : ∀ n ∈ s, (B.filter fun p => m p = n) = n.divisorsAntidiagonal := by
    intro n hn
    obtain ⟨hn0,hny⟩ := mem_Icc.mp hn
    ext ⟨i,j⟩
    simp only [B,m,s,mem_filter,mem_product,mem_Icc,Nat.mem_divisorsAntidiagonal]
    constructor
    · intro a
      exact ⟨a.2,by omega⟩
    · rintro ⟨e,hn⟩
      have hi := Nat.le_of_dvd hn0 (show i ∣ n by rw [←e]; exact dvd_mul_right _ _)
      have hj := Nat.le_of_dvd hn0 (show j ∣ n by rw [←e]; exact dvd_mul_left _ _)
      have hh : i ≠ 0 ∧ j ≠ 0 := by
        rw [←e] at hn
        exact not_or.mp (mt mul_eq_zero.mpr hn)
      exact ⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,e⟩
  calc
    _ = ∑ n ∈ s, ∑ p ∈ B with m p = n, u p := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      rw [h n hn,ArithmeticFunction.mul_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun p hp => by
        simp only [u,m,(Nat.mem_divisorsAntidiagonal.mp hp).1]
    _ = ∑ p ∈ B with m p ∈ s, u p := sum_fiberwise_eq_sum_filter B s m u
    _ = _ := by
      rw [Finset.sum_filter, show B = s ×ˢ s from rfl, Finset.sum_product]
      refine Finset.sum_congr rfl ?_
      intro i hi
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hp : 1 ≤ i*j := Nat.mul_pos
        (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1
      simp only [s,mem_Icc,u,m,hp,true_and]

def tail (Y : ℕ) (f g : ArithmeticFunction ℝ) :=
  ∑ d ∈ Icc 1 Y, ∑ e ∈ Icc 1 Y, ∑ l ∈ Icc 1 Y,
    if Y < d*(e*l) then f d * (g e * g l) else 0

theorem firstSum_square (Y : ℕ) (f g : ArithmeticFunction ℝ) :
    firstSum Y f * (firstSum Y g)^2 - firstSum Y (f*(g*g)) = tail Y f g := by
  have triple : firstSum Y (f*(g*g)) =
      ∑ d ∈ Icc 1 Y, ∑ e ∈ Icc 1 Y, ∑ l ∈ Icc 1 Y,
        if d*(e*l) ≤ Y then f d * (g e * g l) else 0 := by
    have first := expand Y f (g*g) (fun _ => 1)
    simp only [one_mul] at first
    rw [firstSum, first]
    refine Finset.sum_congr rfl ?_
    intro d hd
    have second := expand Y g g (fun t => if d*t ≤ Y then f d else 0)
    simp only [ite_mul,zero_mul] at second
    rw [second]
    refine Finset.sum_congr rfl ?_
    intro e _
    refine Finset.sum_congr rfl ?_
    intro l _
    split_ifs with h1 h2 h3 <;> try rfl
    have hh : e*l ≤ d*(e*l) := Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp hd).1
    omega
  rw [triple, firstSum,firstSum,sq,tail]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro d _
  refine Finset.sum_congr rfl ?_
  intro e _
  refine Finset.sum_congr rfl ?_
  intro l _
  by_cases h : d*(e*l) ≤ Y
  · simp [h, not_lt_of_ge h]
  · simp [h,lt_of_not_ge h]

def residual (a : ℕ → ℝ) (M : ℕ) :=
  linearPart (fun p => if p ∣ M then a p else 0)

def inverseAway (a : ℕ → ℝ) (M : ℕ) :=
  inverseRoot (fun p => if p ∣ M then 0 else a p)

/-- The finite identity. The retained coefficients are supported on the
squarefree divisors of the chosen modulus. -/
theorem finite_inverse (Y M : ℕ) (a : ℕ → ℝ) :
    firstSum Y (linearPart a) * (firstSum Y (inverseAway a M))^2 -
      firstSum Y (residual a M) = tail Y (linearPart a) (inverseAway a M) := by
  have h : linearPart a * (inverseAway a M * inverseAway a M) = residual a M :=
    convolution a M
  rw [← h, firstSum_square]

#print axioms finite_inverse
end
end ThreeCubesResearch.InverseSquare
