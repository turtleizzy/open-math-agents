import TotalSumSpectralStrip

/-! A double coordinate at a single auxiliary prime excludes every shift
in a finite square class. A finite averaging identity gives the sign of
the complementary character contribution. -/
namespace ThreeCubesResearch.TotalSumFrequencyMask
open TotalSumSpectralStrip

theorem offset_square {R : Type*} [CommRing R] (a b y : R) :
    cubic (a+2*b) a y-(a^3+2*b^3)=6*b*(y-b)^2 := by unfold cubic;ring

theorem forbidden {F : Type*} [Field F] (a b y k j : F) (jn : j≠0)
    (js : IsSquare j) (nsk : ¬IsSquare (6*b*k)) :
    cubic (a+2*b) a y≠a^3+2*b^3+j*k := by
  intro bad
  obtain ⟨r,hr⟩ := js
  have rn : r≠0 := by intro e;apply jn;rw [hr,e];ring
  apply nsk
  refine ⟨6*b*(y-b)/r,?_⟩
  have H := offset_square a b y
  rw [bad] at H
  field_simp
  rw [hr] at H
  linear_combination 6*b*H

theorem exact_strip (s d k g x y n : ℤ) (dk : d=k*g) (kp : 0<k)
    (relaxed : k∣cubic s x y-n) (small : 2*|cubic s x y-n|<d)
    (excluded : ∀ j : ℤ, j≠0 → 2*|j|<g → cubic s x y≠n+j*k) :
    cubic s x y=n := by
  obtain ⟨j,hj⟩ := relaxed
  rw [hj,abs_mul,abs_of_pos kp,dk] at small
  have jj : 2*|j|<g := by
    apply (mul_lt_mul_iff_right₀ kp).mp
    linarith only [small,show 2*(k*|j|)=k*(2*|j|) by ring]
  by_cases z : j=0
  · simp [z] at hj;omega
  · exact (excluded j z jj (by linarith [mul_comm k j])).elim

theorem positive_complement {A B : Type*} [Fintype B] [DecidableEq B]
    (X : Finset A) (Y : Finset B) (w : A → B → ℝ)
    (nonnegative : ∀ a b, 0≤w a b)
    (recovery : ∀ a∈X, ∀ b∉Y, w a b=0) :
    let full := ∑ a∈X, ∑ b∈Y,w a b
    let projected := (Y.card:ℝ)/(Fintype.card B:ℝ) * ∑ a∈X,∑ b,w a b
    projected=(Y.card:ℝ)/(Fintype.card B:ℝ)*full ∧ 0≤full-projected := by
  dsimp
  have all : (∑ a∈X,∑ b,w a b)=∑ a∈X,∑ b∈Y,w a b := by
    apply Finset.sum_congr rfl
    intro a ha
    exact (Finset.sum_subset (Finset.subset_univ Y) (fun b _ hb => recovery a ha b hb)).symm
  rw [all]
  have small : (Y.card:ℝ)/(Fintype.card B:ℝ)≤1 := by
    by_cases h : Fintype.card B=0
    · simp [h]
    exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).mpr (by exact_mod_cast Finset.card_le_univ Y)
  constructor
  · rfl
  · apply sub_nonneg.mpr
    exact mul_le_of_le_one_left (Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => nonnegative a b))) small

end ThreeCubesResearch.TotalSumFrequencyMask
#print axioms ThreeCubesResearch.TotalSumFrequencyMask.offset_square
#print axioms ThreeCubesResearch.TotalSumFrequencyMask.forbidden
#print axioms ThreeCubesResearch.TotalSumFrequencyMask.exact_strip
#print axioms ThreeCubesResearch.TotalSumFrequencyMask.positive_complement
