import Dec29MixedDiffValue

/-! Using small integer coefficients to keep a centred square root away from the endpoints. -/
namespace ThreeCubesResearch.MixedDiff

open FiniteDiff

def Mass (L : List ℕ) (H : ℤ) : Prop :=
  ∀ (g : ℤ), 0 < g → ∀ f : ℕ → ℤ, (∀ i ≤ L.sum, |f i| < g) →
    |mixed L f 0| < H*g

variable {L : List ℕ} {A B c G H : ℤ}

theorem margin (hl : 0 ∉ L) (hm : Mass L H) (gp : 0 < G) (hg : H*G ≤ (3:ℤ)^depth L)
    (ha : ¬(3:ℤ) ∣ A) (hc : ¬(3:ℤ) ∣ c) (hb : (3:ℤ) ∣ B-A) :
    ∃ i : ℕ, i ≤ L.sum ∧ ∃ t : ℤ, (3:ℤ) ∣ t-1 ∧
      (3:ℤ)^(depth L+1) ∣ B+3*c*i-A*t^2 ∧ 2*|t| +G ≤ 3^(depth L+1) := by
  let Q := (3:ℤ)^(depth L+1)
  have sol (i : ℕ) := centered_root ha (B:=B+3*c*i) (N:=depth L+1)
    (by rw [add_sub_right_comm]; exact dvd_add hb ⟨c*i,by ring⟩) (by omega)
  choose t ht et ct using sol
  have he := value L hl ha (by omega : ¬(3:ℤ) ∣ B) hc ht et
  let u : ℕ → ℤ := fun i => 2*t i - if 0 ≤ t i then Q else -Q
  have hv : Exact (depth L) (mixed L u 0) := by
    apply he.transfer (b:=1) (u:=2) (by decide) (by decide)
    apply mixed_congr
    intro i
    unfold u
    split
    · exact ⟨-1,by unfold Q;ring⟩
    exact ⟨1,by unfold Q;ring⟩
  have hn : mixed L u 0 ≠ 0 := fun h => hv.not_dvd (h ▸ dvd_zero _)
  have lo := Int.le_of_dvd (abs_pos.mpr hn) (show (3:ℤ)^depth L ∣ |mixed L u 0| by
    rcases le_total 0 (mixed L u 0) with h|h
    · rw [abs_of_nonneg h]; exact hv.dvd
    rw [abs_of_nonpos h,dvd_neg]
    exact hv.dvd)
  by_contra h
  apply not_lt_of_ge (hg.trans lo)
  apply hm G gp u
  intro i hi
  have hw : ¬ 2*|t i| +G ≤ Q := fun h' => h ⟨i,hi,t i,ht i,et i,h'⟩
  have hc' : 2*|t i| ≤ Q := ct i
  unfold u
  rw [abs_lt]
  split <;> rename_i h0
  · rw [abs_of_nonneg h0] at hw hc'
    omega
  rw [abs_of_neg (not_le.mp h0)] at hw hc'
  omega

#print axioms margin

end ThreeCubesResearch.MixedDiff
