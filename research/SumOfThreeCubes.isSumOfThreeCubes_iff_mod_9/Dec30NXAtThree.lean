import Dec30NXPositive

/-! The residues at depths two and three modulo twenty four. -/

namespace ThreeCubesResearch.NX
open ICN

set_option maxHeartbeats 2000000

namespace Exchange

variable {n p h t y r : ℤ}

theorem lead_mark (z : ℕ) (u : F) (hu : u ≠ 0) :
    ∃ m : ℕ, z < m ∧ mark m (-u) (-u) = (-1,0,-u) := by
  obtain ⟨m,hm,h⟩ : ∃ m : ℕ, 0 < m ∧ mark m (-u) (-u) = (-1,0,-u) := by
    rcases (show ∀ a:F, a ≠ 0 → a=1 ∨ a= -1 by decide) u hu with e|e
    · rw [e]
      exact ⟨2,by decide,by decide +kernel⟩
    rw [e]
    exact ⟨3,by decide,by decide +kernel⟩
  have eq (i : ℕ) : mark (m+24*i) (-u) (-u) = (-1,0,-u) := by
    induction i with
    | zero => simpa using h
    | succ i ih =>
      rw [Nat.mul_succ,←add_assoc,mark_period _ _ _ (neg_ne_zero.mpr hu)
        (neg_ne_zero.mpr hu),ih]
  exact ⟨m+24*z,by omega,eq z⟩

theorem positive_seed (hp : 2≤p) (hh : 1≤h)
    (hn : (n:F) ≠ 0) (ep : (p:F) = -n) (eh : (h:F) = -n) (Z : ℤ) :
    ∃ m t y r, 0 < m ∧ Path m p h t y r ∧ 0<t ∧ 0<y ∧ Z<t ∧
      (t:F) = n ∧ (y:F) = 0 ∧ (r:F)=1 := by
  obtain ⟨m,hm,eq⟩ := lead_mark Z.toNat n hn
  have cp : (p:F) ≠ 0 := by rw [ep]; exact neg_ne_zero.mpr hn
  have ch : (h:F) ≠ 0 := by rw [eh]; exact neg_ne_zero.mpr hn
  obtain ⟨t,y,r,v,ht,hy⟩ := positive_path m hp hh cp ch
  have e := v.residue cp ch
  rw [ep,eh,eq] at e
  unfold state at e
  rw [ep,eh] at e
  have check : ∀ a t' y' r' : F, a≠0 →
      (-a*t',-a * -a*y',-a*r')=(-1,0,-a) → t'=a ∧ y'=0 ∧ r'=1 := by decide +kernel
  have l := v.high
  rw [abs_of_pos ht] at l
  exact ⟨m,t,y,r,by omega,v,ht,hy,by omega,check _ _ _ _ hn e⟩

#print axioms lead_mark
#print axioms positive_seed

end Exchange

end ThreeCubesResearch.NX
