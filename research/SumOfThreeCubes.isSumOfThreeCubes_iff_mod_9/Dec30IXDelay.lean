import Mathlib

/-! Degree progression unless an active terminal denominator forces a drop. -/
namespace ThreeCubesResearch.IX.Delay

/-- The small inactive degrees that may still decrease. The second
index is the multiplicity at the incoming change. -/
def exceptional (d g : ℤ) : Prop :=
  ∃ m : ℤ, 5 ≤ m ∧ m ≤ 8 ∧ d = 2*m ∧
    (m ≤ 5 ∨ (2*d+1)*m + (2*d-1)*g ≤ 7*m*g)

/-- A decrease at an inactive law either starts at degree ≤10
or requires enough coverage at that law for the second inequality. -/
theorem inactive {a k d g : ℤ} (ha : 6 ≤ a) (hd : d = 2*a-2)
    (hk : 3*k ≤ 2*a) (h₁ : a-k ≤ 3)
    (h₂ : 2 < a-k → (2*d+1)*(a-1)+(2*d-1)*g ≤ 7*(a-1)*g) :
    exceptional d g := by
  refine ⟨a-1, by omega, by omega, by omega, ?_⟩
  by_cases h : a-1 ≤ 5
  · exact Or.inl h
  · exact Or.inr (h₂ (by omega))

/-- Entry to one of these degrees from a strictly smaller degree
is excluded by the zero-price slope bounds. -/
theorem no_entry {a b d k u e f : ℤ}
    (h : exceptional b e) (hm : e < a-1)
    (hd : 3*f = a+d-1) (hb : 3*e = a+b-1)
    (hk : a < 2*k) (hk' : 3*k ≤ f+a+1)
    (hu : a ≤ 2*u) (hu' : 3*u+1 ≤ e+a) :
    b ≤ d := by
  obtain ⟨m,hm₀,hm₁,rfl,hc⟩ := h
  have hmin : e ≥ 6 := by omega
  have hmax : e ≤ 13 := by omega
  interval_cases m <;> norm_num at hc <;> interval_cases e <;> omega

/-- Equality of the two orders strictly below a−1 is impossible
when the two slope identities apply. -/
theorem no_tie {a k u e : ℤ}
    (he : u < e) (h₀ : 2*u ≥ a)
    (h : (4*k-2*a-1)*(4*e-2*a+1) =
           (4*u-2*a+1)*(4*e-2*a+3)) : False := by
  rcases lt_or_ge u k with h'|h'
  · nlinarith [mul_le_mul_of_nonneg_right
      (show (2:ℤ) ≤ (4*k-2*a-1) - (4*u-2*a+1) by omega)
      (show 0 ≤ 4*e-2*a+1 by omega)]
  · nlinarith [mul_le_mul_of_nonneg_right
      (show 4*k-2*a-1 ≤ 4*u-2*a+1 by omega)
      (show 0 ≤ 4*e-2*a+1 by omega)]

/-- Labels −1,0 correspond to exceptional and other inactive runs.
Label 1 is for active terminal denominators of positive Y-order.
Label 2 is for active denominators with a pure X coefficient. -/
structure Step (d b s t : ℤ) : Prop where
  data : ∃ a e f k u : ℤ, 6 ≤ a ∧ 2*k > a ∧ 3*k ≤ f+a+1 ∧
    2*u ≥ a ∧ 3*u+1 ≤ e+a ∧ f ≤ a-1 ∧ e ≤ a ∧
    3*e=a+b-1 ∧ 3*f=a+d-1 ∧
    (s ≤ 0 → d=2*a-2 ∧ (e<a-1 → s = -1)) ∧
    (s=2 → f=k) ∧
    (s=1 → d ≤ b) ∧
    (s=1 → e=f → e < a-1 →
       (4*k-2*a-1)*(4*e-2*a+1) =
           (4*u-2*a+1)*(4*e-2*a+3)) ∧
    (a-1≤e → t=2) ∧
    (t= -1 → exceptional b e)

def score (d s : ℤ) : ℤ := if s < 0 then -d else 3*d+s

theorem progress {d b s t : ℤ} (h : Step d b s t)
    (hd : 0 < d) (hb : 0 < b)
    (hs : -1 ≤ s ∧ s ≤ 2) (ht : -1 ≤ t ∧ t ≤ 2) :
    score d s < score b t := by
  obtain ⟨a,e,f,k,u,ha,hk,hk',hu,hu',hf,he,hb',hd',hl,hp,hn,h_eq,hf',hm⟩ := h.data
  have h₁ : t = -1 → b ≤ d := by
    intro h'
    exact no_entry (hm h') (by omega) hd' hb' hk hk' hu hu'
  have h₂ : s = 1 → e = f → e = a-1 := by
    intro h' h''
    by_contra hne
    exact no_tie (by omega) hu (h_eq h' h'' (by omega))
  unfold score
  split_ifs <;> omega

theorem length_bound {n : ℕ} {D : ℤ} {d s : ℕ → ℤ}
    (hdeg : ∀ i ≤ n, 0 < d i ∧ d i ≤ D)
    (hlabel : ∀ i ≤ n, -1 ≤ s i ∧ s i ≤ 2)
    (h : ∀ i < n, Step (d i) (d (i+1)) (s i) (s (i+1))) :
    (n : ℤ) ≤ 4*D+2 := by
  have gain : ∀ j ≤ n, score (d 0) (s 0) + j ≤ score (d j) (s j) := by
    intro j
    induction j with
    | zero => simp
    | succ i ih =>
      intro hi
      have h₁ := ih (by omega)
      have h₂ := progress (h i hi) (hdeg i (by omega)).1 (hdeg _ hi).1
        (hlabel i (by omega)) (hlabel _ hi)
      omega
  have h₀ := hdeg 0 (by omega)
  have h₁ := hdeg n le_rfl
  have h₂ := gain n le_rfl
  have h₃ := hlabel 0 (by omega)
  have h₄ := hlabel n le_rfl
  unfold score at h₂
  split_ifs at h₂ <;> omega

#print axioms inactive
#print axioms no_entry
#print axioms no_tie
#print axioms progress
#print axioms length_bound

end ThreeCubesResearch.IX.Delay
