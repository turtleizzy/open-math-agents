import Dec29StrideGrain

/-! An elementary integer root estimate and a threshold for exact criticality. -/
namespace ThreeCubesResearch.Stride

open Polynomial

variable {P : ℤ[X]} {h r : ℕ} {t : ℤ}

theorem Grain.sample (p : Grain h 18 P) (hp : P≠0) :
    ∃ i : ℕ, i ≤ 18 ∧ P.eval (i:ℤ) ≠ 0 := by
  by_contra e
  push Not at e
  have sub : (Finset.range 19).image (Nat.cast : ℕ → ℤ) ⊆ P.roots.toFinset := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    rw [Multiset.mem_toFinset,mem_roots hp]
    exact e i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have g := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range] at g
  have u := g.trans (Multiset.toFinset_card_le _)
  have l := (card_roots' P).trans p.deg
  omega

theorem Grain.root (p : Grain h 18 P) (hp : P≠0) (ht : P.eval t=0) : Bits (h+91) t := by
  obtain ⟨i,hi,ne⟩ := p.sample hp
  have sm : Bits 5 (i:ℤ) := by unfold Bits; rw [abs_of_nonneg (by positivity)]; norm_num; omega
  have dv := sub_dvd_eval_sub (i:ℤ) t P
  rw [ht,sub_zero] at dv
  have a := (p.size sm).1.dvd ne dv
  rw [show t=(i:ℤ)-(i-t) by ring]
  exact (sm.sub a).mono (by omega)

theorem Grain.critical (p : Grain h 18 P) (ht : P.eval t=0)
    (l : 20*(h+100) ≤ r) (d : Deep r ((derivative P).eval t)) :
    (derivative P).eval t=0 := by
  by_cases hp : P=0
  · simp [hp]
  exact (p.size (p.root hp ht)).2.zero d (by omega)

#print axioms Grain.root
#print axioms Grain.critical

end ThreeCubesResearch.Stride
