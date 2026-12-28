import Dec28XSExchange

/-!
A positive dyadic carry bound. Adding each individual power of two can
increase the necessary prefix length by at most one, after reordering.
-/
namespace ThreeCubesResearch.XS.Binary

open Finset

theorem carry_bound {ι : Type} (S : Finset ι) (f : ι → ℕ) {n : ℤ} {k N : ℕ}
    (p : 0<n) (lt : n<2^k) (h : (2:ℤ)^N ∣ n+∑ i∈S,(2:ℤ)^f i) :
    N<k+S.card := by
  classical
  induction S using Finset.strongInductionOn generalizing n k with
  | _ S ih =>
    by_cases hN : N<k
    · omega
    obtain ⟨i,hi,fi⟩ : ∃ i∈S, f i<k := by
      by_contra! h'
      have e := dvd_sub ((pow_dvd_pow (2:ℤ) (le_of_not_gt hN)).trans h)
        (dvd_sum (s:=S) (fun i hi => pow_dvd_pow (2:ℤ) (h' i hi)))
      rw [add_sub_cancel_right] at e
      exact lt.not_ge (Int.le_of_dvd p e)
    have u : 0<n+(2:ℤ)^f i := by positivity
    have v : n+(2:ℤ)^f i<2^(k+1) := by
      rw [pow_succ]
      have := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) fi.le
      omega
    rw [←add_sum_erase S _ hi,← add_assoc] at h
    have e := ih _ (erase_ssubset hi) u v h
    rw [card_erase_of_mem hi] at e
    have := card_pos.mpr ⟨i,hi⟩
    omega

def Pile (v : ℤ) (K : ℕ) : Prop :=
  ∃ (ι : Type) (S : Finset ι) (f : ι → ℕ), v=∑ i∈S,(2:ℤ)^f i ∧ S.card≤K

theorem Pile.add {v w : ℤ} {J K : ℕ} (h : Pile v J) (g : Pile w K) :
    Pile (v+w) (J+K) := by
  obtain ⟨ι,S,f,rfl,e⟩ := h
  obtain ⟨κ,T,g,rfl,h'⟩ := g
  refine ⟨ι ⊕ κ,S.disjSum T,Sum.elim f g,?_,?_⟩
  · rw [sum_disjSum]
    rfl
  · rw [card_disjSum]
    omega

theorem Pile.bound {v n : ℤ} {K k N : ℕ} (h : Pile v K) (p : 0<n) (lt : n<2^k)
    (d : (2:ℤ)^N ∣ n+v) : N<k+K := by
  obtain ⟨ι,S,f,rfl,e⟩ := h
  exact (carry_bound S f p lt d).trans_le (Nat.add_le_add_left e _)

def bits (S : Finset ℕ) : ℤ := ∑ i∈S,(2:ℤ)^i

def low (S : Finset ℕ) (k : ℕ) : Finset ℕ := S.filter (·<k)

theorem low_subset (S : Finset ℕ) (k : ℕ) : low S k ⊆ S := filter_subset _ _

theorem low_nonneg (S : Finset ℕ) (k : ℕ) : 0≤bits (low S k) := by
  unfold bits
  exact sum_nonneg (fun _ _ => by positivity)

theorem low_cap (S : Finset ℕ) (k : ℕ) : bits (low S k)<2^k := by
  have e : low S k ⊆ range k := fun i hi => mem_range.mpr (mem_filter.mp hi).2
  have d : ∑ i∈range k,(2:ℤ)^i = 2^k-1 := by simpa using geom_sum_mul (2:ℤ) k
  unfold bits
  refine (sum_le_sum_of_subset_of_nonneg e (fun i _ _ => by positivity)).trans_lt ?_
  rw [d]
  omega

theorem low_mod (S : Finset ℕ) (k : ℕ) : bits (low S k) ≡ bits S [ZMOD (2:ℤ)^k] := by
  apply Int.modEq_iff_dvd.mpr
  unfold bits
  rw [← sum_sdiff_eq_sub (low_subset S k)]
  apply dvd_sum
  intro i hi
  obtain ⟨a,b⟩ := mem_sdiff.mp hi
  have e : k ≤ i := le_of_not_gt (fun h => b (mem_filter.mpr ⟨a,h⟩))
  exact pow_dvd_pow _ e

def triples (S : Finset ℕ) := S ×ˢ (S ×ˢ S)

def weight (t : ℕ × ℕ × ℕ) := t.1+t.2.1+t.2.2

theorem cube_sum (S : Finset ℕ) :
    bits S^3=∑ t∈triples S,(2:ℤ)^weight t := by
  simp only [triples,sum_product,weight,pow_add,bits,show (3:ℕ)=1+1+1 by rfl,
    pow_one,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

theorem cube_gap (S : Finset ℕ) (k : ℕ) :
    Pile (bits S^3-bits (low S k)^3) (S.card^3) := by
  have e := low_subset S k
  have d : triples (low S k)⊆triples S := product_subset_product e (product_subset_product e e)
  refine ⟨_,triples S \ triples (low S k),weight,?_,?_⟩
  · rw [cube_sum,cube_sum,sum_sdiff_eq_sub d]
  · refine (card_le_card sdiff_subset).trans_eq ?_
    rw [triples,card_product,card_product]
    ring

#print axioms carry_bound
#print axioms cube_gap
end ThreeCubesResearch.XS.Binary
