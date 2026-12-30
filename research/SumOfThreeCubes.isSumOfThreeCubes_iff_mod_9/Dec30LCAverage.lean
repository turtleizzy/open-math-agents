import Dec30LCFolner

/-! Total variation under cubed prime shifts, tested uniformly on all functions with values between zero and one. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

open SCrit SCrit.Dyadic

variable {A₀ : Finset α} {base : α → ℕ} {E : Finset ℕ} {N Q : ℕ}

open SumOfThreeCubes

variable {P : Finset ℕ} {u : ℕ}

open RootBarrier
variable {c d r₀ : ℕ}

open Filter

variable {x y : ℕ}

def avg (A : Finset ℕ) (g : ℕ → ℝ) : ℝ := (∑ x ∈ A, g x) / (A.card:ℝ)

theorem sum_change {g : ℕ → ℝ} (w : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (I J : Finset ℕ) :
    (∑ x ∈ I, g x) ≤ (∑ x ∈ J, g x) + ((I \ J).card:ℝ) := by
  have a : (∑ x ∈ I \ J, g x) ≤ ((I \ J).card:ℝ) := by
    simpa using sum_le_card_nsmul (I \ J) g 1 (fun x _ => (w x).2)
  have b : (∑ x ∈ I ∩ J, g x) ≤ ∑ x ∈ J, g x :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun x _ _ => (w x).1)
  have e : (I \ J) ∪ (I ∩ J) = I := by ext; simp; tauto
  have d : Disjoint (I \ J) (I ∩ J) := disjoint_left.mpr fun _ h k =>
    (mem_sdiff.mp h).2 (mem_inter.mp k).2
  have t := sum_union (f:=g) d
  rw [e] at t
  linarith only [a,b,t]

theorem avg_change (hp : 0 < p) (A : Finset ℕ)
    {g : ℕ → ℝ} (w : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) :
    |avg A (fun q => g (p^3*q)) - avg A g| ≤ ((lost p A).card:ℝ)/A.card := by
  let f (x : ℕ) := p^3*x
  let B := A.image f
  have inj : Function.Injective f := fun _ _ e => mul_left_cancel₀ (pow_ne_zero _ hp.ne') e
  have z : (B \ A).card = (A \ B).card := card_sdiff_comm (card_image_of_injOn inj.injOn)
  have t := sum_change w B A
  rw [z] at t
  have b := sum_change w A B
  have e : ∑ x ∈ B, g x = ∑ x ∈ A, g (p^3*x) := sum_image inj.injOn
  unfold avg
  rw [←sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ A.card from Nat.cast_nonneg _),←e]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change |(∑ x ∈ B, g x)-(∑ x ∈ A, g x)| ≤ ((A \ B).card:ℝ)
  exact abs_le.mpr ⟨by linarith only [b],by linarith only [t]⟩

theorem Folner.tv {f : ℕ → Finset ℕ} (u : Folner n f) (hp : p.Prime) (h : Eligible n p) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ g : ℕ → ℝ, (∀ x, g x ∈ Set.Icc (0:ℝ) 1) →
      |avg (f i) (fun q => g (p^3*q)) - avg (f i) g| < ε := by
  intro ε e
  obtain ⟨k,l⟩ := exists_nat_one_div_lt e
  filter_upwards [u.shifts p hp h (k+1)] with i t
  intro g w
  have a : (0:ℝ) < (f i).card := by exact_mod_cast card_pos.mpr (u.nonempty i)
  apply (avg_change hp.pos _ w).trans_lt
  apply lt_of_le_of_lt _ l
  rw [div_le_div_iff₀ a (by positivity),mul_comm,one_mul]
  exact_mod_cast t

#print axioms avg_change
#print axioms Folner.tv

end
end ThreeCubesResearch.LC
