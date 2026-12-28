import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

/-!
A finite Fourier transform for square counts with Liouville coefficients.
The divisor mask uses Möbius inversion, so no hypothesis about Gauss sums
is needed in the transform theorem, even at even or nonsquarefree levels.
-/

noncomputable section
namespace ThreeCubesResearch.Dec27GE.Twist

open Finset ArithmeticFunction

def squareMask (n : ℕ) : ℂ := if n.sqrt ^ 2 = n then 1 else 0

theorem squareMask_eq_one (n : ℕ) : squareMask n = 1 ↔ IsSquare n := by
  have h : (n.sqrt ^ 2 = n) ↔ IsSquare n := by
    rw [sq, ← Nat.exists_mul_self]
    exact exists_congr fun _ => eq_comm
  unfold squareMask
  split_ifs with hs
  · simp [h.mp hs]
  · simp [mt h.mpr hs]

def maskCoeff (n : ℕ) : ℂ :=
  ∑ x ∈ n.divisorsAntidiagonal, (moebius x.1 : ℂ) * squareMask x.2

theorem divisor_mask (n : ℕ) (hn : 0 < n) :
    ∑ a ∈ n.divisors, maskCoeff a = squareMask n :=
  (sum_eq_iff_sum_mul_moebius_eq (f := maskCoeff) (g := squareMask)).mpr
    (fun _ _ => rfl) n hn

theorem gcd_square_test (D q : ℕ) (hD : D ≠ 0) :
    IsSquare (Nat.gcd D q) ↔
      ∃ b : ℕ, b^2 ∣ D ∧ b^2 ∣ q ∧ (D/b^2).Coprime (q/b^2) := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_, ?_, ?_⟩ <;> rw [sq, ← hb]
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.gcd_dvd_right _ _
    · exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left q hD.bot_lt)
  · rintro ⟨b, h₁, h₂, h₃⟩
    change Nat.gcd (D/b^2) (q/b^2) = 1 at h₃
    rw [Nat.gcd_div h₁ h₂] at h₃
    refine ⟨b, ?_⟩
    have h := Nat.mul_div_cancel' (Nat.dvd_gcd h₁ h₂)
    rw [h₃, mul_one, sq] at h
    exact h.symm

variable (N : ℕ) [NeZero N]

def gauss (q : ℕ) : ℂ :=
  ∑ j : ZMod N, ZMod.stdAddChar ((q : ZMod N) * j^2)

def liftedCount (a : ℕ) (h : ZMod N) : ℂ :=
  ∑ j : ZMod N, ∑ k ∈ range a,
    if h = j^2 + ((N/a : ℕ) : ZMod N) * k then 1 else 0

def zagier (h : ZMod N) : ℂ :=
  ∑ a ∈ N.divisors, (maskCoeff a / a) * liftedCount N a h

theorem geometric_sum (a q : ℕ) (ha : a ∣ N) :
    (∑ k ∈ range a, ZMod.stdAddChar ((q : ZMod N) * ((N/a : ℕ) : ZMod N)) ^ k)
      = if a ∣ q then (a : ℂ) else 0 := by
  let u := (q : ZMod N) * ((N/a : ℕ) : ZMod N)
  have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne _)
  have hna : 0 < N/a :=
    Nat.div_pos (Nat.le_of_dvd hn ha) (Nat.pos_of_dvd_of_pos ha hn)
  have hu : ZMod.stdAddChar u = 1 ↔ a ∣ q := by
    rw [← (ZMod.stdAddChar (N := N)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff]
    unfold u
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    nth_rw 1 [← Nat.div_mul_cancel ha]
    rw [mul_comm q, Nat.mul_dvd_mul_iff_left hna]
  by_cases haq : a ∣ q
  · rw [if_pos haq]
    change (∑ k ∈ range a, ZMod.stdAddChar u ^ k) = _
    simp [hu.mpr haq]
  · rw [if_neg haq, geom_sum_eq (mt hu.mp haq)]
    have hm : a • u = 0 := by
      unfold u
      rw [nsmul_eq_mul, mul_left_comm, ← Nat.cast_mul, Nat.mul_div_cancel' ha]
      simp
    rw [← AddChar.map_nsmul_eq_pow, hm, AddChar.map_zero_eq_one, sub_self, zero_div]

theorem lifted_transform (a q : ℕ) (ha : a ∣ N) :
    (∑ h : ZMod N, liftedCount N a h * ZMod.stdAddChar ((q : ZMod N) * h))
      = gauss N q * (if a ∣ q then (a : ℂ) else 0) := by
  unfold liftedCount gauss
  simp only [sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm, ← geometric_sum N a q ha, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_ite_eq' univ _ _, if_pos (mem_univ _), mul_add, AddChar.map_add_eq_mul,
    ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← mul_assoc, mul_comm _ (k : ZMod N)]

theorem zagier_transform (q : ℕ) :
    (∑ h : ZMod N, zagier N h * ZMod.stdAddChar ((q : ZMod N) * h))
      = squareMask (Nat.gcd N q) * gauss N q := by
  have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne _)
  have hg : (Nat.gcd N q).divisors = N.divisors.filter (· ∣ q) := by
    ext a
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, (Nat.gcd_pos_of_pos_left q hn).ne', hn.ne']
  unfold zagier
  simp only [sum_mul, mul_assoc]
  rw [sum_comm, ← divisor_mask _ (Nat.gcd_pos_of_pos_left q hn), hg, sum_filter, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  have ha' := (Nat.mem_divisors.mp ha).1
  have haz : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors ha).ne'
  rw [← mul_sum, lifted_transform N a q ha']
  by_cases hd : a ∣ q
  · rw [if_pos hd, if_pos hd, mul_comm (gauss N q), ← mul_assoc, div_mul_cancel₀ _ haz]
  · rw [if_neg hd, if_neg hd, mul_zero, mul_zero, zero_mul]


theorem kernel_card (q : ℕ) :
    #{a : ZMod N | (q : ZMod N)*a = 0} = Nat.gcd N q := by
  let g := Nat.gcd N q
  let m := N/g
  have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne _)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left q hn
  have hd : g ∣ N := Nat.gcd_dvd_left _ _
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hd) hg
  have hmg : m*g = N := Nat.div_mul_cancel hd
  have hqg : q/g*g = q := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hdiv (a : ZMod N) : (q : ZMod N)*a = 0 ↔ m ∣ a.val := by
    have hc : m.Coprime (q/g) := Nat.coprime_div_gcd_div_gcd hg
    have ha : (q : ZMod N)*a = ((q*a.val : ℕ) : ZMod N) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [ha, ZMod.natCast_eq_zero_iff, ← hc.dvd_mul_left]
    conv_rhs => rw [← Nat.mul_dvd_mul_iff_right hg, hmg, mul_right_comm (q/g), hqg]
  have hcast (i : ℕ) (hi : i < g) : ((i*m : ℕ) : ZMod N).val = i*m := by
    apply ZMod.val_natCast_of_lt
    rw [mul_comm, ← hmg]
    exact Nat.mul_lt_mul_of_pos_left hi hm
  change _ = g
  rw [← card_range g]
  apply card_nbij' (fun a : ZMod N => a.val/m) (fun i => ((i*m : ℕ) : ZMod N))
  · intro a _
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul hm, mul_comm, hmg]
    exact a.val_lt
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _, (hdiv _).mpr ?_⟩
    rw [hcast i (mem_range.mp hi)]
    exact Nat.dvd_mul_left _ _
  · intro a ha
    have hdv := (hdiv a).mp (mem_filter.mp ha).2
    dsimp
    rw [Nat.div_mul_cancel hdv, ZMod.natCast_zmod_val]
  · intro i hi
    dsimp
    rw [hcast i (mem_range.mp hi), Nat.mul_div_cancel _ hm]

def oppositeGauss (q : ℕ) : ℂ :=
  ∑ j : ZMod N, ZMod.stdAddChar (-((q : ZMod N) * j^2))

theorem gauss_product (q : ℕ) (hN : Odd N) :
    gauss N q * oppositeGauss N q = (Nat.gcd N q : ℂ) * (N : ℂ) := by
  have hu : IsUnit (2 : ZMod N) := by
    rw [← Nat.cast_two, ZMod.isUnit_iff_coprime]
    exact hN.coprime_two_left
  have hp (b : ZMod N) :
      ∑ a : ZMod N, ZMod.stdAddChar ((q : ZMod N) * a^2) *
        ZMod.stdAddChar (-((q : ZMod N) * b^2)) =
       ∑ j : ZMod N, ZMod.stdAddChar ((q : ZMod N)*j^2) *
        ZMod.stdAddChar (b*(2*((q : ZMod N)*j))) := by
    symm
    refine Fintype.sum_equiv (Equiv.addRight b) _ _ fun j => ?_
    rw [show Equiv.addRight b j = j+b from rfl, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1
    ring
  unfold gauss oppositeGauss
  rw [mul_sum]
  simp only [sum_mul, hp]
  rw [sum_comm, ← kernel_card N q, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  by_cases hj : (q : ZMod N)*j = 0
  · rw [if_pos (hu.mul_right_eq_zero.mpr hj), if_pos hj, sq, ← mul_assoc, hj,
      zero_mul, AddChar.map_zero_eq_one, one_mul]
  · rw [if_neg (mt hu.mul_right_eq_zero.mp hj), if_neg hj, Nat.cast_zero, mul_zero]

/-- Average the test over all square shifts. -/
def shiftedMean (h : ZMod N) : ℂ :=
  (∑ j : ZMod N, zagier N (h+j^2)) / N

theorem shifted_transform (q : ℕ) (hN : Odd N) :
    (∑ h : ZMod N, shiftedMean N h * ZMod.stdAddChar ((q : ZMod N) * h)) =
      squareMask (Nat.gcd N q) * (Nat.gcd N q : ℂ) := by
  have hshift (j : ZMod N) :
      (∑ h : ZMod N, zagier N (h+j^2) * ZMod.stdAddChar ((q : ZMod N) * h)) =
      squareMask (Nat.gcd N q) * gauss N q *
        ZMod.stdAddChar (-((q : ZMod N) * j^2)) := by
    rw [← zagier_transform, sum_mul]
    refine Fintype.sum_equiv (Equiv.addRight (j^2)) _ _ fun h => ?_
    rw [show Equiv.addRight (j^2) h = h+j^2 from rfl, mul_assoc,
      ← AddChar.map_add_eq_mul, mul_add, add_neg_cancel_right]
  unfold shiftedMean
  simp only [div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  simp only [hshift]
  rw [← mul_sum, mul_assoc]
  change squareMask _ * (gauss N q * oppositeGauss N q) / N = _
  rw [gauss_product N q hN, ← mul_assoc,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

#print axioms kernel_card
#print axioms gauss_product
#print axioms shifted_transform

#print axioms squareMask_eq_one
#print axioms divisor_mask
#print axioms gcd_square_test
#print axioms geometric_sum
#print axioms lifted_transform
#print axioms zagier_transform

end ThreeCubesResearch.Dec27GE.Twist
