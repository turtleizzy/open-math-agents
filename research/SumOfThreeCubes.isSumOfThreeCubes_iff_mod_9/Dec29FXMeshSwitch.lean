import Dec29FXMeshFamily

/-! Switching between pure powers in a multiplicative interval. -/
namespace ThreeCubesResearch.MeshSharp

def Band (E M L : ℕ) : Prop := E ≤ L^2 ∧ L^2 ≤ M^4 * E

variable {E M L p q i j : ℕ}

theorem Band.pos (h : Band E M L) (he : 0 < E) : 0 < L := by
  by_contra! z
  have e := h.1
  simp [Nat.eq_zero_of_le_zero z] at e
  omega

theorem reaches (E : ℕ) (hp : p.Prime) : ∃ i : ℕ, E ≤ (p^i)^2 := by
  have h : E < p^E := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
  exact ⟨E,h.le.trans (le_self_pow₀ (pow_pos hp.pos _ : 0 < p^E)
    (by decide : (2:ℕ) ≠ 0))⟩

noncomputable def atExp (E : ℕ) (hp : p.Prime) := Nat.find (reaches E hp)

theorem atExp.bound (E : ℕ) (hp : p.Prime) :
    E ≤ (p ^ atExp E hp)^2 := Nat.find_spec (reaches E hp)

theorem atExp.min (hp : p.Prime) (h : E ≤ (p^i)^2) :
    atExp E hp ≤ i := Nat.find_min' (reaches E hp) h

theorem atExp.band (hp : p.Prime) (mp : p ≤ M) (he : 0 < E) :
    Band E M (p ^ atExp E hp) := by
  refine ⟨atExp.bound E hp,?_⟩
  have hM := hp.one_le.trans mp
  cases e : atExp E hp with
  | zero =>
      rw [pow_zero,one_pow]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | succ k =>
      have h : (p^k)^2 < E := by
        by_contra! bad
        have := atExp.min hp bad
        omega
      rw [pow_succ p k,mul_comm (p^k),mul_pow]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_left mp 2).trans
        (Nat.pow_le_pow_right hM (by decide : 2 ≤ 4))) h.le

/-- Along the walk, decrease the exponent of p whenever the lower
bound still holds. Otherwise increase the exponent of q. -/
theorem switch_pair {α : Type*} (f : ℕ → α)
    (hp : p.Prime) (hq : q.Prime) (mp : p ≤ M) (mq : q ≤ M) (he : 0 < E)
    (keep : ∀ (i j m : ℕ), m = p ∨ m = q →
      Band E M (p^i*q^j) → Band E M (m*(p^i*q^j)) →
      f (p^i*q^j) = f (m*(p^i*q^j))) :
    f (p ^ atExp E hp) = f (q ^ atExp E hq) := by
  let J := atExp E hq
  have walk (d : ℕ) : ∀ i j : ℕ, i+(J-j) ≤ d → j ≤ J →
      Band E M (p^i*q^j) → f (p^i*q^j) = f (q^J) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i j len jJ b
      cases i with
      | zero =>
          simp only [pow_zero,one_mul] at b ⊢
          have : J ≤ j := atExp.min hq b.1
          rw [le_antisymm jJ this]
      | succ i =>
          have eq : p^(i+1)*q^j = p*(p^i*q^j) := by ring
          rw [eq] at b ⊢
          by_cases down : E ≤ (p^i*q^j)^2
          · have smaller : Band E M (p^i*q^j) := by
              refine ⟨down,le_trans ?_ b.2⟩
              exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hp.pos) _
            rw [← keep i j p (Or.inl rfl) smaller b]
            exact ih (i+(J-j)) (by omega) i j le_rfl jJ smaller
          · have room : j < J := by
              by_contra! bad
              have ej := le_antisymm jJ bad
              apply down
              rw [ej]
              exact (atExp.bound E hq).trans (Nat.pow_le_pow_left
                (Nat.le_mul_of_pos_left _ (pow_pos hp.pos i)) _)
            have bigger : Band E M (q*(p*(p^i*q^j))) := by
              refine ⟨b.1.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hq.pos) _),?_⟩
              calc
                _ = q^2*(p^2*(p^i*q^j)^2) := by ring
                _ ≤ M^2*(M^2*E) := Nat.mul_le_mul (Nat.pow_le_pow_left mq _)
                  (Nat.mul_le_mul (Nat.pow_le_pow_left mp _) (Nat.le_of_not_ge down))
                _ = M^4 * E := by ring
            have go := keep (i+1) j q (Or.inr rfl)
            rw [eq] at go
            rw [go b bigger]
            have eq' : q*(p*(p^i*q^j)) = p^(i+1)*q^(j+1) := by ring
            rw [eq'] at bigger ⊢
            exact ih (i+1+(J-(j+1))) (by omega) (i+1) (j+1) le_rfl room bigger
  simpa [J] using walk (atExp E hp + J) (atExp E hp) 0 (by simp) (Nat.zero_le J)
    (by simpa using atExp.band hp mp he)

#print axioms atExp.band
#print axioms switch_pair

end ThreeCubesResearch.MeshSharp
