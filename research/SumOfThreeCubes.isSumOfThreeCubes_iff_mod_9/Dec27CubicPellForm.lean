import Dec27ReciprocalUnit
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! An elementary cubic Pell argument. A small linear form gives a bounded, nonzero norm. -/
namespace ThreeCubesResearch.ReciprocalPlane

variable {d r s t : ℤ}

def Noncube (d : ℤ) : Prop := ∀ k : ℤ, d≠k^3

theorem Noncube.homogeneous (hd : Noncube d) {x y : ℤ} (he : d*x^3=y^3) : x=0 := by
  by_contra hx
  obtain ⟨k,hk⟩ := (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp
    (show x^3∣y^3 from ⟨d,by rw [←he,mul_comm]⟩)
  apply hd k
  apply mul_right_cancel₀ (pow_ne_zero 3 hx)
  rw [he,hk,mul_pow,mul_comm]

theorem norm_ne (hd : Noncube d) (h : s≠0 ∨ t≠0) : norm d r s t ≠ 0 := by
  intro e
  have f := cancel_quadratic d r 1 t s
  simp only [one_mul,e,zero_mul] at f
  have hv : V r 1 t s=0 := hd.homogeneous (y:=-U d r 1 t s) (by linear_combination f)
  have hu : U d r 1 t s=0 := by
    rw [hv,zero_pow (by decide : 3≠0),mul_zero,add_zero] at f
    exact (Classical.byContradiction fun h0 => (pow_ne_zero 3 h0) f)
  unfold U at hu
  unfold V at hv
  have ht : t=0 := hd.homogeneous (y:=s) (by linear_combination t*hu+s*hv)
  subst t
  have : s^2=0 := by linear_combination -hv
  exact h.elim (fun q => q (Classical.byContradiction fun h0 => (pow_ne_zero 2 h0) this)) (fun q => q rfl)

theorem real_factor (x r s t : ℝ) :
    norm (x^3) r s t = (r+s*x+t*x^2) *
      (r^2+(s*x)^2+(t*x^2)^2-r*(s*x)-r*(t*x^2)-(s*x)*(t*x^2)) := by
  unfold norm
  ring

open Finset Int in
theorem linear_form (x y : ℝ) {N : ℕ} (hn : 0<N) :
    ∃ r s t : ℤ, (s≠0 ∨ t≠0) ∧ |s|≤(N:ℤ) ∧ |t|≤(N:ℤ) ∧
      |(r:ℝ)+s*x+t*y| *(N:ℝ)^2 ≤ 1 := by
  let L : ℤ × ℤ → ℝ := fun p => p.1*x+p.2*y
  let f : ℤ × ℤ → ℤ := fun p => ⌊fract (L p)*(N:ℝ)^2⌋
  let D := Icc (0:ℤ) N
  have hp : 0<(N:ℝ)^2 := by positivity
  have card : #(Ico (0:ℤ) ((N:ℤ)^2)) < #(D ×ˢ D) := by
    rw [card_product,Int.card_Ico,sub_zero,←Nat.cast_pow,Int.toNat_natCast]
    simp only [D,Int.card_Icc,sub_zero,Int.toNat_natCast_add_one]
    nlinarith
  have hf : Set.MapsTo f (↑(D ×ˢ D)) (↑(Ico (0:ℤ) ((N:ℤ)^2))) := by
    intro p _
    apply mem_Ico.mpr
    refine ⟨floor_nonneg.mpr (mul_nonneg (fract_nonneg _) hp.le),floor_lt.mpr ?_⟩
    push_cast
    exact mul_lt_of_lt_one_left hp (fract_lt_one _)
  obtain ⟨⟨i,j⟩,hij,⟨k,l⟩,hkl,hne,he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to card hf
  simp only [D,mem_product,mem_Icc] at hij hkl
  refine ⟨⌊L (k,l)⌋-⌊L (i,j)⌋,i-k,j-l,?_,?_,?_,?_⟩
  · by_contra! h
    exact hne (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
  · rw [abs_le];omega
  · rw [abs_le];omega
  · rw [←abs_of_pos hp,←abs_mul]
    convert (abs_sub_lt_one_of_floor_eq_floor he).le using 2
    congr 1
    simp only [L,fract,cast_sub]
    ring

#print axioms linear_form
#print axioms norm_ne
end ThreeCubesResearch.ReciprocalPlane
