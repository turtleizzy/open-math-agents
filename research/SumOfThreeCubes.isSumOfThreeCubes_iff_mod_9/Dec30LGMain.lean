import Dec30LGDescent

/-! Recovery of every small residue from one shortest direction for all nonzero levels. -/
namespace ThreeCubesResearch.LG

open Stride FX.Mesh DyadicCount
open scoped Classical
set_option maxHeartbeats 900000

noncomputable section

variable {n C K r : ℤ} {b q d t m s j k h Y L : ℕ}
  {U V W X Z : Vec} {T : ℕ → Vec}


open Finset
variable {N : Vec} {a c u v H B R : ℤ} {i : Fin 3}

variable {f g l z o J M D P : ℕ} {A E F G : Vec} {x y w : ℤ}

variable {C₀ : ℤ} {R₀ W₀ V₀ : ℕ}

variable {P₀ : Vec} {d₀ q₀ B₀ m₀ : ℤ}


variable {F₀ : ℕ → Vec}


theorem odd_output (s : Row n T) (p : 0 < b) (l : 601 ≤ Y) (d : Deep T b Y)
    (r : Range (1000000*2^j) T b (4^j*Y^58)) (o : HasOdd (T 2)) :
    Output T b Y (4^j*Y^55) := by
  have a : Stage T b Y := by
    refine ⟨p,l,fun m u v => ?_,d⟩
    have k := le_mul_of_one_le_left (Nat.zero_le (Y^58)) (by exact one_le_pow₀ (by decide) : 1 ≤ (4:ℕ)^j)
    exact (r m u (v.trans k)).weaken
      (le_mul_of_one_le_right (by decide) (one_le_pow₀ (by decide)))
  exact (a.output s o).enlarge (le_mul_of_one_le_left (Nat.zero_le _) (one_le_pow₀ (by decide)))

theorem times_four (j Y m : ℕ) : 4^j*Y^m*4 ≤ 4^(j+1)*Y^m := by
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem transport_power (s : Row n T) (p : 0 < b) (l : 601 ≤ Y) (d : Deep T b Y)
    (r : Range (1000000*2^j) T b (4^j*Y^58)) (z : ¬(8:ℤ)^(j+1) ∣ n) :
    Output T b Y (4^j*Y^55) := by
  induction j generalizing n T with
  | zero =>
    apply odd_output s p l d r
    by_contra f
    obtain ⟨F₀,a⟩ := half_row s f
    obtain ⟨v,h,_⟩ := a.descend s
    exact z (by rw [pow_one];exact ⟨v,h⟩)
  | succ j ih =>
    by_cases f : HasOdd (T 2)
    · exact odd_output s p l d r f
    obtain ⟨F₀,a⟩ := half_row s f
    obtain ⟨v,h,w⟩ := a.descend s
    have e : ¬(8:ℤ)^(j+1) ∣ v := by
      intro u
      apply z
      rw [pow_succ',h]
      exact mul_dvd_mul_left _ u
    have g : 2*(1000000*(2:ℤ)^j) ≤ 1000000*2^(j+1) := by
      rw [pow_succ]
      exact le_of_eq (by ring)
    exact a.lift s p (ih w (a.deep s p d) (a.range p r g (times_four _ _ _)) e)
      (times_four _ _ _)

theorem transport (s : Row n T) (z : n ≠ 0) (p : 0 < b) (l : 601 ≤ Y)
    (d : Deep T b Y) (r : Range (1000000*|n|) T b (n.natAbs*Y^58)) :
    Output T b Y (n.natAbs*Y^55) := by
  let j := Nat.log 8 n.natAbs
  have h : 8^j ≤ n.natAbs := Nat.pow_log_le_self _ (Int.natAbs_ne_zero.mpr z)
  have e : ¬(8:ℤ)^(j+1) ∣ n := by
    intro f
    have g := Nat.le_of_dvd (Int.natAbs_pos.mpr z) (Int.natAbs_dvd_natAbs.mpr f)
    norm_num [Int.natAbs_pow] at g
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < (8:ℕ)) n.natAbs).not_ge g
  have k : 4^j ≤ n.natAbs := (Nat.pow_le_pow_left (by decide : 4 ≤ 8) j).trans h
  have x : (2:ℤ)^j ≤ |n| := by
    rw [←Int.natCast_natAbs]
    exact_mod_cast (Nat.pow_le_pow_left (by decide : 2 ≤ 4) j).trans k
  apply Output.enlarge _ (Nat.mul_le_mul_right (Y^55) k)
  apply transport_power s p l d _ e
  exact fun m u v => (r m u (v.trans (Nat.mul_le_mul_right _ k))).weaken
    (mul_le_mul_of_nonneg_left x (by decide))

#print axioms transport_power
#print axioms transport

end
end ThreeCubesResearch.LG
