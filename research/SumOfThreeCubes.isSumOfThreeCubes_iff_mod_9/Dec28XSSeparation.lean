import Dec28XSPatterns

/-!
An explicit finite precision at which a nonzero polynomial in the
dyadic series for disjoint recurring colors is detected.
-/
namespace ThreeCubesResearch.XS.Sparse
open Finset

variable {ι : Type*} [DecidableEq ι] {S : Set ℕ} {C D J : ℕ} {c : ℕ → ι}
  {A : Finset (ι →₀ ℕ)} {a : ι →₀ ℕ} {u : List ℕ}

theorem force_term (iso : Isolated S D ∅ u) (uc : u.map c=word a)
    (maximal : ∀ b ∈ A, (word b).length ≤ (word a).length)
    {b : ι →₀ ℕ} (hb : b∈A) {l : List ℕ} (hl : l∈terms S c J b)
    (lo : u.sum-D≤l.sum) (hi : l.sum≤u.sum+D) : b=a ∧ l.sum=u.sum := by
  obtain ⟨o,n,e⟩ := of_term hl
  have len : l.length ≤ u.length := by
    have bound := maximal b hb
    rw [←uc,List.length_map] at bound
    exact n.le.trans bound
  have perm := iso.unique l o len (by unfold Close; omega)
  have h := perm.map c
  rw [uc,e] at h
  exact ⟨word_injective h,perm.sum_eq⟩

theorem clear (iso : Isolated S D ∅ u) (uc : u.map c=word a)
    (maximal : ∀ b ∈ A, (word b).length ≤ (word a).length)
    (p : (ι →₀ ℕ) → ℤ) (J : ℕ)
    (t : ℕ) (lo : u.sum-D≤t) (hi : t≤u.sum+D) (ne : t≠u.sum) :
    digit A p (terms S c J) t=0 := by
  apply sum_eq_zero
  intro b hb
  have e : ((terms S c J b).filter (fun l => l.sum=t))=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨d,rfl⟩ := mem_filter.mp hl
    exact ne (force_term iso uc maximal hb d lo hi).2
  rw [e,card_empty,Nat.cast_zero,mul_zero]

theorem active (iso : Isolated S D ∅ u) (uc : u.map c=word a)
    (maximal : ∀ b ∈ A, (word b).length ≤ (word a).length) (ha : a∈A)
    (p : (ι →₀ ℕ) → ℤ) (pa : p a≠0) (j : u.sum<J) :
    digit A p (terms S c J) u.sum≠0 := by
  rw [digit,sum_eq_single_of_mem a ha]
  · have e : u∈terms S c J a := patterns_mem.mpr ⟨fun k hk =>
      slice_mem.mpr ⟨(sum_ge hk).trans_lt j,iso.over _ hk⟩,uc⟩
    have hpos := card_pos.mpr
      (show ((terms S c J a).filter (fun l => l.sum=u.sum)).Nonempty from
        ⟨u,mem_filter.mpr ⟨e,rfl⟩⟩)
    exact mul_ne_zero pa (Int.natCast_ne_zero.mpr hpos.ne')
  · intro b hb ne
    have e : ((terms S c J b).filter (fun l => l.sum=u.sum))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro l hl
      obtain ⟨d,w⟩ := mem_filter.mp hl
      exact ne (force_term iso uc maximal hb d (by omega) (by omega)).1
    rw [e,card_empty,Nat.cast_zero,mul_zero]

theorem separate (g : Gap S C) (hc : Recurs S c) (hA : A.Nonempty)
    (p : (ι →₀ ℕ) → ℤ) (nz : ∀ a∈A, p a≠0) :
    ∃ J : ℕ, ¬(2:ℤ)^J ∣
      ∑ a ∈ A, p a * ∏ i ∈ a.support, (block (slice S J) c i)^a i := by
  obtain ⟨a,ha,mx⟩ := A.exists_max_image (fun b => (word b).length) hA
  obtain ⟨D,hd⟩ := pow_unbounded_of_one_lt
    (∑ b∈A, |p b| * (cost C (word b).length:ℤ)) (by decide : (1:ℤ)<2)
  obtain ⟨u,uc,iso⟩ := isolate g hc (word a) D
  let J := u.sum+D+1
  refine ⟨J,?_⟩
  intro d
  simp_rw [term S c J] at d
  change (2:ℤ)^J ∣ expansion A p (terms S c J) at d
  have eq := dvd_sub d (truncate_expansion A p (terms S c J) J)
  rw [sub_sub_cancel] at eq
  apply survive (digit A p (terms S c J)) _ (active iso uc mx ha p (nz _ ha)
    (by dsimp [J]; omega)) (clear iso uc mx p J) eq
  intro t
  refine (g.digit_bound _ _ _ (fun b => (word b).length) ?_ t).trans_lt hd
  intro i _ l hl
  exact ⟨(of_term hl).1,(of_term hl).2.1⟩

#print axioms separate
end ThreeCubesResearch.XS.Sparse
