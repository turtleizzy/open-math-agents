import Mathlib

/-! Finite length for the indicated sequence of degrees and two types. -/
namespace ThreeCubesResearch.IX.Hinge

/-- A finite step across one zero-price run of degree a, between
positive degrees d,b. The booleans indicate inactive terminal denominators
at the incoming and the following positive-to-zero changes. -/
structure Step (d b : ℤ) (L L' : Bool) : Prop where
  data : ∃ a e u : ℤ, 5 ≤ a ∧ 2*u ≥ a ∧ e ≥ 3*u-a+1 ∧ e ≤ a-1 ∧
    3*e=a+b-1 ∧
    (L=true → d=2*a-2 ∧ (e<a-1 → a≤9)) ∧
    (L=false → 2*d=a+5 ∧ (e<a-1 → e=5*u-2*a+1)) ∧
    (L'=true → e<a-1)

/-- The lower coverage bounds m x ≥ (m−3/4)E and
m y ≥ (m−1/4)E cannot hold with the cubic overlap bound. -/
theorem overlap {m x y E : ℝ} (hm : 5 ≤ m) (hE : 0 < E)
    (hx : (m-3/4)*E ≤ m*x) (hy : (m-1/4)*E ≤ m*y)
    (hxy : 4*(x+y) ≤ 7*E) : False := by
  nlinarith [mul_le_mul_of_nonneg_left hxy (show 0 ≤ m by linarith)]

/-- Small inactive cases can form a descending prefix only. -/
def potential (d : ℤ) (L : Bool) : ℤ :=
  if L then if d ≤ 16 then -d else 2*d else 2*d+1

theorem progress {d b : ℤ} {L L' : Bool} (h : Step d b L L') :
    potential d L < potential b L' := by
  obtain ⟨a,e,u,ha,hu,he,h₁,h₂,h₃,h₄,h₅⟩ := h.data
  cases L <;> cases L' <;> simp [potential] at *
  all_goals try split_ifs
  all_goals omega

theorem range {d D : ℤ} (hd : 0 ≤ d) (hD : d ≤ D) (L : Bool) :
    -D ≤ potential d L ∧ potential d L ≤ 2*D+1 := by
  unfold potential
  split_ifs <;> omega

/-- The number of transitions between positive runs is bounded
solely by the degree cap. -/
theorem length_bound {n : ℕ} {D : ℤ} {d : ℕ → ℤ} {L : ℕ → Bool}
    (hdeg : ∀ i ≤ n, 0 ≤ d i ∧ d i ≤ D)
    (h : ∀ i < n, Step (d i) (d (i+1)) (L i) (L (i+1))) :
    (n : ℤ) ≤ 3*D+1 := by
  have gain : ∀ j ≤ n, potential (d 0) (L 0) + j ≤ potential (d j) (L j) := by
    intro j
    induction j with
    | zero => simp
    | succ i ih =>
      intro hi
      have h₁ := ih (by omega)
      have h₂ := progress (h i hi)
      omega
  have h₀ := (range (hdeg 0 (by omega)).1 (hdeg 0 (by omega)).2 (L 0)).1
  have h₁ := (range (hdeg n le_rfl).1 (hdeg n le_rfl).2 (L n)).2
  have h₂ := gain n le_rfl
  omega

#print axioms overlap
#print axioms progress
#print axioms range
#print axioms length_bound

end ThreeCubesResearch.IX.Hinge
