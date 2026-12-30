import Dec30LCCriterion

/-! Bounding the face lost by a prime shift on a finite divisor box. -/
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

def face (L p : ℕ) := L.divisors.filter fun x => ¬ p ∣ x

theorem powers_cancel (hp : p.Prime) (sx : ¬ p ∣ x)
    (sy : ¬ p ∣ y) (e : p^i*x = p^j*y) : i = j ∧ x = y := by
  have l {i j x y : ℕ} (s : ¬ p ∣ x) (u : p^i*x = p^j*y) : j ≤ i := by
    by_contra! h
    have d : p^(i+1) ∣ p^i*x := u.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow p h) y
    rw [pow_succ] at d
    exact s ((mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp d)
  have h := le_antisymm (l sy e.symm) (l sx e)
  subst j
  exact ⟨rfl,mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) e⟩

theorem face_count (hp : p.Prime) (d : p^k ∣ L) :
    k * (face L p).card ≤ L.divisors.card := by
  rw [←card_range k,←card_product]
  apply card_le_card_of_injOn fun z : ℕ × ℕ => p^z.1*z.2
  · intro z u
    obtain ⟨h,e⟩ := mem_product.mp u
    obtain ⟨s,t⟩ := mem_filter.mp e
    obtain ⟨v,l⟩ := Nat.mem_divisors.mp s
    have a : p^z.1 ∣ L := (pow_dvd_pow p (mem_range.mp h).le).trans d
    exact Nat.mem_divisors.mpr ⟨((hp.coprime_iff_not_dvd.mpr t).pow_left _).mul_dvd_of_dvd_of_dvd a v,l⟩
  intro z u w h e
  have l := powers_cancel hp (mem_filter.mp (mem_product.mp u).2).2
    (mem_filter.mp (mem_product.mp h).2).2 e
  exact Prod.ext l.1 l.2

#print axioms face_count

end
end ThreeCubesResearch.LC
