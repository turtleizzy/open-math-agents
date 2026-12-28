import Dec28XSSurplus

/-! Sparse exponents with uniformly bounded population in each dyadic shell. -/
namespace ThreeCubesResearch.XS.Sparse

open Finset Filter
open scoped Classical

variable {S T : Set ℕ} {K a b x : ℕ} {p : ℕ → ℕ}

noncomputable def box (S : Set ℕ) (a b : ℕ) : Finset ℕ :=
  (Icc a b).filter (fun x => x∈S)

theorem in_box : x∈box S a b ↔ a≤x ∧ x≤b ∧ x∈S := by
  simp only [box,mem_filter,mem_Icc,and_assoc]

theorem box_le {D E : ℕ} (h : S ⊆ T) (ha : D≤a) (hb : b≤E) : box S a b ⊆ box T D E := by
  intro x hx
  obtain ⟨l,u,s⟩ := in_box.mp hx
  exact in_box.mpr ⟨ha.trans l,u.trans hb,h s⟩

def Quota (S : Set ℕ) (p : ℕ → ℕ) (K : ℕ) : Prop :=
  (∀ i∈S, 1≤p i) ∧
  ∀ D : ℕ, ∀ᶠ N : ℕ in atTop, (∑ i ∈ box S N (2*N+D), p i) ≤ K

def Bounded (S : Set ℕ) : Prop := ∃ K : ℕ, ∀ N : ℕ, (box S N (2*N)).card ≤ K

theorem Quota.lower (q : Quota S p K) {A : Finset ℕ} (h : ∀ i∈A, i∈S) :
    A.card ≤ ∑ i∈A, p i := by
  simpa using sum_le_sum (s:=A) (fun i hi => q.1 i (h i hi))

theorem Quota.bounded (q : Quota S p K) : Bounded S := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (q.2 0)
  refine ⟨K+(box S 0 (2*m)).card,?_⟩
  intro N
  by_cases h : m≤N
  · have e := hm N h
    rw [add_zero] at e
    exact ((q.lower (fun _ hi => (in_box.mp hi).2.2)).trans e).trans (Nat.le_add_right _ _)
  · have e := card_le_card (box_le (Set.Subset.refl S) (Nat.zero_le N)
      (show 2*N≤2*m by omega))
    omega

theorem Bounded.quota (b : Bounded S) : ∃ K, Quota S (fun _ => 1) K := by
  obtain ⟨k,hk⟩ := b
  refine ⟨k+k,fun _ _ => le_rfl,?_⟩
  intro D
  filter_upwards [eventually_ge_atTop D] with N hn
  simp only [sum_const,smul_eq_mul,mul_one]
  have h : box S N (2*N+D) ⊆ box S N (2*N) ∪ box S (2*N) (2*(2*N)) := by
    intro i hi
    obtain ⟨l,u,s⟩ := in_box.mp hi
    rcases le_total i (2*N) with m|m
    · exact mem_union_left _ (in_box.mpr ⟨l,m,s⟩)
    · exact mem_union_right _ (in_box.mpr ⟨m,by omega,s⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add (hk _) (hk _)))

theorem Bounded.long (b : Bounded S) (t : ℕ) :
    ∃ K : ℕ, ∀ n, (box S n (t*(n+1))).card ≤ K := by
  obtain ⟨k,h⟩ := b
  induction t with
  | zero =>
    refine ⟨k,fun n => (card_le_card ?_).trans (h n)⟩
    exact box_le (Set.Subset.refl S) le_rfl (by simp)
  | succ t ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨k+r+k,?_⟩
    intro n
    by_cases v : t=0
    · subst t
      have sub : box S n ((0+1)*(n+1)) ⊆ box S n (2*n) ∪ box S (n+1) (2*(n+1)) := by
        intro i hi
        obtain ⟨l,u,s⟩ := in_box.mp hi
        by_cases w : i≤2*n
        · exact mem_union_left _ (in_box.mpr ⟨l,w,s⟩)
        · exact mem_union_right _ (in_box.mpr ⟨by omega,by omega,s⟩)
      exact ((card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add (h _) (h _)))).trans (by omega)
    have sub : box S n ((t+1)*(n+1)) ⊆ box S n (t*(n+1)) ∪
        box S (t*(n+1)) (2*(t*(n+1))) := by
      intro i hi
      obtain ⟨l,u,s⟩ := in_box.mp hi
      rcases le_total i (t*(n+1)) with m|m
      · exact mem_union_left _ (in_box.mpr ⟨l,m,s⟩)
      · have le := Nat.mul_le_mul_right (n+1) (by omega : t+1≤2*t)
        exact mem_union_right _ (in_box.mpr ⟨m,by rw [mul_assoc] at le; omega,s⟩)
    exact ((card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (hr _) (h _)))).trans (by omega)

theorem Bounded.bins (b : Bounded S) (t : ℕ) : ∃ K, ∀ a, (bin S t a).card ≤ K := by
  by_cases h : t=0
  · subst t
    refine ⟨1,fun a => ?_⟩
    rw [←card_singleton (0:ℕ)]
    apply card_le_card
    intro x hx
    obtain ⟨_,u,l⟩ := in_bin.mp hx
    rw [mem_singleton]
    omega
  obtain ⟨k,hk⟩ := b.long (2*t)
  refine ⟨k,fun a => (card_le_card ?_).trans (hk (a/t))⟩
  intro x hx
  obtain ⟨s,u,l⟩ := in_bin.mp hx
  have lt := Nat.lt_mul_div_succ a (show 0<t by omega)
  apply in_box.mpr
  refine ⟨?_,?_,s⟩
  · exact (Nat.mul_le_mul_left_iff (show 0<t by omega)).mp ((Nat.mul_div_le a t).trans l)
  · rw [mul_assoc]
    omega

noncomputable def Bounded.bound (b : Bounded S) (t : ℕ) := (b.bins t).choose

theorem Bounded.bin_card (b : Bounded S) (t a : ℕ) :
    (bin S t a).card ≤ b.bound t := (b.bins t).choose_spec a

#print axioms Bounded.bins
end ThreeCubesResearch.XS.Sparse
