import Dec30LCAverage

/-! A real-valued asymptotic version of the remaining density input restricted to uniform finite samples. -/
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

open scoped Topology

def Separated (n : ℤ) (T : ℕ → Vec) (t : ℝ) (q : ℕ) : Prop :=
  (∀ X, Hit n T q X → t*(q:ℝ)^4 < (sz X:ℝ)^3) ∧
  (∀ X Y, Hit n T q X → Hit n T q Y → X ≠ Y → t*(q:ℝ)^4 < (sz (X-Y):ℝ)^3)

def indicator (n : ℤ) (T : ℕ → Vec) (t : ℝ) (q : ℕ) : ℝ :=
  if Separated n T t q then 1 else 0

def Asymptotic (n : ℤ) (T : ℕ → Vec) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ f : ℕ → Finset ℕ, (∀ i, (f i).Nonempty) →
    (∀ i, ∀ q ∈ f i, Eligible n q) → (∀ i, ∀ q ∈ f i, i ≤ q) →
    (∀ p, p.Prime → Eligible n p → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, ∀ g : ℕ → ℝ, (∀ x, g x ∈ Set.Icc (0:ℝ) 1) →
        |avg (f i) (fun q => g (p^3*q)) - avg (f i) g| < ε) →
    Tendsto (fun i => avg (f i) (indicator n T t)) atTop (𝓝 0)

theorem tiny_iff_real (X : Vec) (q h : ℕ) :
    ¬ Tiny h q X ↔ (1/(2:ℝ)^(4*h))*q^4 < (sz X:ℝ)^3 := by
  rw [Tiny,not_le,div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity),mul_comm ((sz X:ℝ)^3)]
  norm_cast

theorem away_real (n : ℤ) (T : ℕ → Vec) (m q : ℕ) :
    (away n T m q:ℝ) = indicator n T (1/2^(4*height m)) q := by
  have e : Separated n T (1/2^(4*height m)) q ↔
      ¬(Good n T (height m) q ∨ Close n T (height m) q) := by
    simp only [Separated,←tiny_iff_real,Good,Close,not_or,not_exists,not_and]
  unfold away indicator
  rw [e]
  split_ifs <;> simp_all

theorem Asymptotic.sparse (s : Asymptotic n T) : Sparse n T := by
  intro m f h
  have r := s (1/2^(4*height m)) (by positivity) f h.nonempty h.eligible h.large
    (fun _ hp e => h.tv hp e)
  filter_upwards [r.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with i u
  have z : (0:ℝ) < (f i).card := by exact_mod_cast card_pos.mpr (h.nonempty i)
  change avg (f i) (indicator n T (1/2^(4*height m))) < 1/4 at u
  unfold avg at u
  simp only [←away_real] at u
  rw [div_lt_div_iff₀ z (by norm_num),mul_comm,one_mul] at u
  exact_mod_cast u

theorem represents_of_asymptotic (row : Row n T) (slow : Slow 1 3 T) (s : Asymptotic n T) :
    IsSumOfThreeCubes n := represents_of_sparse row slow s.sparse

#print axioms away_real
#print axioms Asymptotic.sparse
#print axioms represents_of_asymptotic

end
end ThreeCubesResearch.LC
