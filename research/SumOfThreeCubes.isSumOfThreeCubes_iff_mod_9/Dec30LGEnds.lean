import Dec30LGEarly

/-! Two widely separated sites with parallel shortest directions force a gap at one intermediate site. -/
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


theorem cross_at (z : V=a • G+(q₀*d₀) • X)
    (s : W=c • G+(q₀*m₀*2^k*2^k) • Z) (u : cross V W=0) (i : Fin 3) :
    q₀*(c*(d₀*cross X G i)) = q₀*((2:ℤ)^(k+k)*(-m₀*cross V Z i)) := by
  rw [pow_add]
  have h := congrFun u i
  rw [z,s] at h
  rw [z]
  fin_cases i <;> simp [cross] at h ⊢ <;> linear_combination h

theorem cross_rise (p : q₀ ≠ 0) (d : ¬2 ∣ d₀) (o : HasOdd G)
    (e : Slice N G (q₀*d₀) V) (u : cross V W=0)
    (s : W=c • G+(q₀*m₀*2^k*2^k) • Z) (f : ¬ (2:ℤ)^k ∣ c) :
    Slice N G (q₀*d₀*2^k) V := by
  obtain ⟨⟨a,X,z⟩,w⟩ := e
  apply Slice.refine z w
  apply cross_odd o
  intro i
  have r := mul_left_cancel₀ p (cross_at z s u i)
  exact Int.prime_two.pow_dvd_of_dvd_mul_left _ d
    ((power_split 2 Int.prime_two _ _ k k ⟨_,r⟩).resolve_left f)

def LongGap (N G : Vec) (q₀ : ℤ) (k : ℕ) :=
  ∃ U : Vec, SCrit.Gap (Slice N G (q₀*2^k)) U (2^k*(100-1))

theorem endpoints (p : q₀ ≠ 0) (d : ¬2 ∣ d₀) (l : 0 < k)
    (t : Clear N G (q₀*m₀*2^k) k)
    (v : SCrit.Gap (Slice N G (q₀*d₀)) V 100)
    (w : SCrit.Gap (Slice N G (q₀*m₀*2^k*2^k)) W 100)
    (e : cross V W=0) :
    LongGap N G (q₀*d₀) k ∨ LongGap N G (q₀*m₀) k := by
  obtain ⟨c,Z,s⟩ := w.mem.1
  by_cases u : (2:ℤ)^k ∣ c
  · exact Or.inr (late_gap l t w s u)
  exact Or.inl ⟨V,early_gap v l (cross_rise p d t.grad v.mem e s u)⟩

#print axioms endpoints

end
end ThreeCubesResearch.LG
