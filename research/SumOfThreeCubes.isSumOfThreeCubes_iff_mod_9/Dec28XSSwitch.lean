import Dec28XSRawBound

/-! One simultaneous unrestricted transition suffices for all exact signed
triples. Only finite prefixes are tested. -/
namespace ThreeCubesResearch.XS.Binary

open Finset

def cutoff (x : Short) (N : ℕ) : Short where
  val j := x.val (min j N)
  bound j := (x.bound _).trans_le (pow_le_pow_right₀ (by decide) (min_le_left _ _))
  stable j := by
    by_cases h : j<N
    · rw [min_eq_left h.le,min_eq_left h]
      exact x.stable _
    · rw [min_eq_right (by omega : N≤j),min_eq_right (by omega : N≤j+1),sub_self]
      exact dvd_zero _

theorem cutoff_acc {n : ℤ} {x y z : Short} {j N r : ℕ} (e : Precise n x y z j r)
    (hj : j≤N) : Precise n (cutoff x N) (cutoff y N) (cutoff z N) j r := by
  simpa only [Precise,cutoff,min_eq_left hj] using e

theorem cutoff_step {x : Short} {j N : ℕ} (s : j<N → Step x j) : Step (cutoff x N) j := by
  by_cases h : j<N
  · simpa only [Step,cutoff,min_eq_left h.le,min_eq_left (show j+1≤N from h)] using s h
  · left
    change x.val (min (j+1) N)=x.val (min j N)
    rw [min_eq_right (by omega : N≤j),min_eq_right (by omega : N≤j+1)]

def changeAt (a : ℤ) (T : ℕ) (j : ℕ) := if j≤T then a%2^j else a

theorem change_mod (a : ℤ) (T j : ℕ) : changeAt a T j ≡ a [ZMOD (2:ℤ)^j] := by
  unfold changeAt
  split
  · exact Int.mod_modEq _ _
  · exact Int.ModEq.refl _

def change (a : ℤ) (T : ℕ) (ha : |a|<2^T) : Short where
  val := changeAt a T
  bound j := by
    unfold changeAt
    split
    · exact (raw a).bound j
    · exact ha.trans_le (pow_le_pow_right₀ (by decide) (by omega))
  stable j := ((change_mod a T j).trans ((change_mod a T (j+1)).symm.of_dvd
    (pow_dvd_pow _ (Nat.le_succ _)))).dvd

theorem change_step {a : ℤ} {T j : ℕ} (ha : |a|<2^T) (ne : j≠T) :
    Step (change a T ha) j := by
  rcases lt_or_gt_of_ne ne with h|h
  · simpa only [Step,change,changeAt,if_pos h.le,if_pos (show j+1≤T from h),raw]
      using raw_step a j
  · left
    simp [change,changeAt,h.not_ge,show ¬j+1≤T by omega]

theorem single_switch {n : ℤ} {J : ℕ} (small : |n|<2^J) :
    (∃ a b c : ℤ, n=a^3+b^3+c^3) ↔
    ∃ (N T : ℕ) (x y z : Short) (W : Finset ℕ),
      lengthBound (2*W.card) J 4≤N ∧ Precise n x y z N 0 ∧
      (∀ j, J≤j → j<N → j≠T → Step x j ∧ Step y j ∧ Step z j) ∧
      (∀ j≤N, j∉W → Precise n x y z j (Nat.sqrt j)) := by
  constructor
  · rintro ⟨a,b,c,rfl⟩
    obtain ⟨T,hT⟩ := pow_unbounded_of_one_lt (|a|+|b|+|c|) (by decide : (1:ℤ)<2)
    have ha : |a|<2^T := by linarith [abs_nonneg b,abs_nonneg c]
    have hb : |b|<2^T := by linarith [abs_nonneg a,abs_nonneg c]
    have hc : |c|<2^T := by linarith [abs_nonneg a,abs_nonneg b]
    let W := range (T+1)
    let N := lengthBound (2*W.card) J 4+(T+1)
    have hit (j r : ℕ) (hj : T<j) : Precise (a^3+b^3+c^3)
        (change a T ha) (change b T hb) (change c T hc) j r := by
      simp [Precise,change,changeAt,hj.not_ge]
    refine ⟨N,T,change a T ha,change b T hb,change c T hc,W,Nat.le_add_right _ _,
      hit _ _ (by unfold N; omega),?_,?_⟩
    · exact fun j _ _ u => ⟨change_step ha u,change_step hb u,change_step hc u⟩
    · intro j _ hj
      have h : T+1≤j := le_of_not_gt (fun e => hj (mem_range.mpr e))
      exact hit j _ h
  · rintro ⟨N,T,x,y,z,W,len,h,st,acc⟩
    by_contra e
    have hn : ¬Represented n := fun ⟨a,b,c,d⟩ => e ⟨a,b,c,d.symm⟩
    have lt := transition_bound (A:={T}) (W:=W) stretch_le stretch_growth small hn
      (cutoff_acc h le_rfl)
      (fun j a t => ⟨cutoff_step (fun b => (st j a b (by simpa using t)).1),
        cutoff_step (fun b => (st j a b (by simpa using t)).2.1),
        cutoff_step (fun b => (st j a b (by simpa using t)).2.2)⟩)
      (fun j u t => cutoff_acc (acc j u t) u)
    rw [card_singleton] at lt
    exact (not_lt.mpr len) lt

#print axioms single_switch
end ThreeCubesResearch.XS.Binary
