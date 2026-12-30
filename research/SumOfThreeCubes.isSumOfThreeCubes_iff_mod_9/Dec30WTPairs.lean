import Dec30WTBox

/-! Summing over finite sets of positive pairs and taking minimal products for labels. -/
namespace ThreeCubesResearch.WT

open Finset CubeDetect Monitor AP
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {M C ε : ℝ} {U T : Finset ℤ} {E W : ℤ → ℝ} {p k j : ℕ} {m : ℤ}

variable {i r s t a b : ℕ} {V : Finset (ℕ × ℕ)}

theorem pairs (h : Cells V) :
    (∑ x ∈ V, (1:ℝ)/height (x.1*x.2)) ≤ 1/2 := by
  let N := V.sup (fun x => (box x).1+(box x).2)+1
  have u (x) (l : x ∈ V) : box x ∈ range N ×ˢ range N := by
    have q := le_sup (f:=fun x => (box x).1+(box x).2) l
    simp only [mem_product,mem_range,N]
    omega
  rw [←sum_fiberwise_of_maps_to u,sum_product]
  exact (sum_le_sum (fun i _ => sum_le_sum (fun j _ => one_box h i j))).trans (total N)

def Pair (m : ℤ) (t : ℕ) := ∃ a b : ℕ, m.natAbs=a*b^2 ∧ a*b=t

theorem any_pair (m : ℤ) : ∃ t, Pair m t := ⟨m.natAbs,m.natAbs,1,by simp⟩

def size (m : ℤ) := Nat.find (any_pair m)

theorem smallest (h : Pair m t) : size m ≤ t := Nat.find_min' (any_pair m) h

theorem chosen : ∃ c : ℤ → ℕ × ℕ, ∀ x : ℤ, x.natAbs=(c x).1*(c x).2^2 ∧
    (c x).1*(c x).2=size x := by
  have r (x : ℤ) := Nat.find_spec (any_pair x)
  unfold Pair at r
  choose a b h using r
  exact ⟨fun x => (a x,b x),h⟩

theorem pair_pos (e : m≠0) (h : m.natAbs=a*b^2) : 0< a ∧ 0< b := by
  have t := Int.natAbs_pos.mpr e
  constructor
  · by_contra! r
    simp [Nat.eq_zero_of_le_zero r] at h
    omega
  by_contra! r
  simp [Nat.eq_zero_of_le_zero r] at h
  omega

def price (m : ℤ) := (1:ℝ)/height (size m)

theorem price_pos : Pos price := by
  intro m y
  obtain ⟨a,b,h,e⟩ := Nat.find_spec (any_pair m)
  have v := pair_pos y.ne h
  change a*b=size m at e
  have t : 0< height (size m) := height_pos (e ▸ Nat.mul_pos v.1 v.2)
  unfold price
  positivity

#print axioms pairs
#print axioms price_pos
end

end ThreeCubesResearch.WT
