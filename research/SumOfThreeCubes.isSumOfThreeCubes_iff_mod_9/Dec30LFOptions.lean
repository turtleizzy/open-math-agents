import Dec30LFSimple

/-! A fixed direction has at most twelve choices per prime, independent of every exponent. -/
namespace ThreeCubesResearch.LF

open scoped Classical
set_option maxHeartbeats 1800000

noncomputable section

variable {R : Type*} [CommRing R]


open Polynomial Finset
open scoped Polynomial

variable {p B : ℕ} {n a b c z : ℤ}

def options (n a b c : ℤ) (p : ℕ) : Finset (ZMod p) :=
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    (eqn (n:ZMod p) a b c).roots.toFinset
  else ∅

theorem options_le (n a b c : ℤ) (p : ℕ) : (options n a b c p).card ≤ 12 := by
  unfold options
  split_ifs with h
  · let _ : Fact p.Prime := ⟨h⟩
    have e := card_roots' (eqn (n:ZMod p) a b c)
    rw [eqn_degree] at e
    exact (Multiset.toFinset_card_le _).trans e
  simp

theorem options_mem (h : p.Prime) (d : (p:ℤ) ∣ dual n z a b c) :
    (z:ZMod p) ∈ options n a b c p := by
  let _ : Fact p.Prime := ⟨h⟩
  have nz : eqn (n:ZMod p) a b c ≠ 0 := by
    intro e
    have k := eqn_degree (n:ZMod p) a b c
    rw [e,natDegree_zero] at k
    contradiction
  rw [options,dif_pos h,Multiset.mem_toFinset,mem_roots nz,IsRoot,eqn_eval]
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd] at d
  unfold dual disc quad at d ⊢
  push_cast at d
  exact d

theorem options_bound {α : Type*} (s : Finset α) (t : α → ℤ)
    (h : 0 < B) (u : ∀ i ∈ s, IsCoprime (B:ℤ) (3*den n (t i) a b c))
    (v : ∀ i ∈ s, (B:ℤ)^2 ∣ dual n (t i) a b c)
    (inj : ∀ i ∈ s, ∀ j ∈ s, (B:ℤ)^2 ∣ t j-t i → i=j) :
    s.card ≤ 12^B.primeFactors.card := by
  let f : α → (p : ℕ) → p ∈ B.primeFactors → ZMod p := fun i _ _ => t i
  have l : s.card ≤ (B.primeFactors.pi (options n a b c)).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      apply Finset.mem_pi.mpr
      intro p hp
      obtain ⟨k,d,_⟩ := Nat.mem_primeFactors.mp hp
      exact options_mem k ((Int.natCast_dvd_natCast.mpr d).trans
        ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans (v _ hi)))
    intro i hi j hj e
    apply inj i hi j hj
    apply dual_lift (u i hi) (v i hi) (v j hj)
    intro p k d
    have g := congrFun (congrFun e p) (Nat.mem_primeFactors.mpr ⟨k,d,h.ne'⟩)
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
    exact g.symm
  apply l.trans
  rw [Finset.card_pi,←prod_const]
  exact prod_le_prod' fun p _ => options_le n a b c p

#print axioms options_bound

end
end ThreeCubesResearch.LF
