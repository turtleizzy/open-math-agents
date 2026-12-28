import Dec28XSPositive
import Dec28XSWindow

/-! Positive binary updates in a finite interval. A coordinate can be
negative or zero, in which case it stays fixed throughout that interval. -/
namespace ThreeCubesResearch.XS.Binary

open Finset

theorem bit_repr {a : ℤ} {k : ℕ} (pos : 0≤a) (ha : a<2^k) :
    ∃ S : Finset ℕ, S⊆range k ∧ a=bits S := by
  induction k generalizing a with
  | zero => exact ⟨∅,empty_subset _,by simp [bits]; norm_num at ha; omega⟩
  | succ k ih =>
    rw [pow_succ] at ha
    by_cases h : a<2^k
    · obtain ⟨S,s,eq⟩ := ih pos h
      exact ⟨S,s.trans (range_mono (Nat.le_succ _)),eq⟩
    obtain ⟨S,s,eq⟩ := ih (a:=a-2^k) (by omega) (by omega)
    refine ⟨insert k S,insert_subset (mem_range.mpr (Nat.lt_succ_self _))
      (s.trans (range_mono (Nat.le_succ _))),?_⟩
    have ne : k∉S := fun h => Nat.lt_irrefl k (mem_range.mp (s h))
    unfold bits at *
    rw [sum_insert ne,←eq]
    ring

def Clean (x : Short) (j : ℕ) : Prop :=
  x.val (j+1)=x.val j ∨ 0<x.val j ∧ x.val (j+1)=x.val j+2^j

def AllClean (x y z : Short) (j : ℕ) : Prop := Clean x j ∧ Clean y j ∧ Clean z j

variable {x y z : Short} {J H L N : ℕ} {n : ℤ}

theorem frozen (p : x.val J≤0) (le : J≤N) (h : ∀ j, J≤j → j<N → Clean x j) :
    x.val N=x.val J := by
  induction N,le using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have e := ih (fun j hj hn => h j hj (by omega))
    rcases h i hi (by omega) with t|t
    · exact t.trans e
    · have := t.1
      omega

theorem clean_light (le : H≤N) (h : ∀ j, H≤j → j<N → Clean x j)
    {S : Finset ℕ} (s : ∀ j, H≤j → j<N → j∉S → x.val (j+1)=x.val j) :
    Light (x.val N) H (H+S.card) := by
  by_cases p : x.val H≤0
  · left
    rw [frozen p le h]
    exact x.bound _
  obtain ⟨A,ha,eq⟩ := bit_repr (le_of_not_ge p) (abs_lt.mp (x.bound H)).2
  let T := (Ico H N).filter (fun j => x.val (j+1)≠x.val j)
  have sub : T⊆S := by
    intro j hj
    obtain ⟨t,ne⟩ := mem_filter.mp hj
    obtain ⟨a,b⟩ := mem_Ico.mp t
    exact by_contra (fun k => ne (s j a b k))
  have d : Disjoint A T := disjoint_left.mpr (by
    intro i hi ti
    have := mem_range.mp (ha hi)
    have := (mem_Ico.mp (mem_filter.mp ti).1).1
    omega)
  have et : bits T=x.val N-x.val H := by
    rw [←sum_Ico_sub x.val le]
    unfold bits T
    rw [sum_filter]
    apply sum_congr rfl
    intro j hj
    obtain ⟨a,b⟩ := mem_Ico.mp hj
    rcases h j a b with e|⟨_,e⟩
    · simp [e]
    · have pow := pow_pos (by decide : (0:ℤ)<2) j
      split <;> omega
  right
  refine ⟨A∪T,?_,(card_union_le _ _).trans (Nat.add_le_add ?_ (card_le_card sub))⟩
  · unfold bits at *
    rw [sum_union d,et,←eq]
    ring
  · simpa using card_le_card ha

theorem terminal (e : Precise n x y z N 0) (le : L≤N) :
    (2:ℤ)^L ∣ x.val L^3+y.val L^3+z.val L^3-n := by
  have u := (((Exchange.congruent x le).pow 3).add ((Exchange.congruent y le).pow 3)).add
    ((Exchange.congruent z le).pow 3)
  exact ((Int.modEq_iff_dvd.mpr ((pow_dvd_pow (2:ℤ) le).trans e)).trans u).dvd

theorem window (small : |n|<2^H) (hn : ¬ Represented n) (h : Precise n x y z N 0)
    (hl : H≤L) (le : L≤N) (c : ∀ j, H≤j → j<L → AllClean x y z j)
    {S : Finset ℕ} (s : ∀ j, H≤j → j<L → j∉S →
      x.val (j+1)=x.val j ∧ y.val (j+1)=y.val j ∧ z.val (j+1)=z.val j) :
    L < 9*H+8+3*(H+S.card)^3 :=
  light_bound small hn (terminal h le)
    (clean_light hl (fun j a b => (c j a b).1) (S:=S) (fun j a b t => (s j a b t).1))
    (clean_light hl (fun j a b => (c j a b).2.1) (fun j a b t => (s j a b t).2.1))
    (clean_light hl (fun j a b => (c j a b).2.2) (fun j a b t => (s j a b t).2.2))

#print axioms clean_light
#print axioms window
end ThreeCubesResearch.XS.Binary
