import Dec28XSIsolation
import Dec28XSCarries
import Mathlib.Data.Finsupp.Multiset

/-! Expanding monomials in the series for disjoint color classes. -/
namespace ThreeCubesResearch.XS.Sparse
open Finset

variable {ι : Type*} {S : Set ℕ} {C J : ℕ} {a b : ι →₀ ℕ}

noncomputable def word (a : ι →₀ ℕ) : List ι := a.toMultiset.toList

theorem word_injective (h : (word a).Perm (word b)) : a=b := by
  classical
  have e := Multiset.coe_eq_coe.mpr h
  unfold word at e
  rw [Multiset.coe_toList,Multiset.coe_toList] at e
  simpa using congrArg Multiset.toFinsupp e

theorem word_product {R : Type*} [CommMonoid R] (x : ι → R) (a : ι →₀ ℕ) :
    ((word a).map x).prod = ∏ i ∈ a.support, x i^a i := by
  rw [word,Multiset.prod_map_toList,Finsupp.toMultiset_map,Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun b => pow_zero b) pow_add]
  rfl

variable [DecidableEq ι]

def block (A : Finset ℕ) (c : ℕ → ι) (i : ι) : ℤ :=
  ∑ k ∈ A with c k=i, (2:ℤ)^k

def patterns (A : Finset ℕ) (c : ℕ → ι) : List ι → Finset (List ℕ)
  | [] => {[]}
  | i::w => ((A.filter (fun k => c k=i)) ×ˢ patterns A c w).image
      (fun p => p.1 :: p.2)

theorem patterns_mem {A : Finset ℕ} {c : ℕ → ι} {w : List ι} {l : List ℕ} :
    l ∈ patterns A c w ↔ (∀ k ∈ l, k∈A) ∧ l.map c=w := by
  induction w generalizing l with
  | nil =>
    cases l <;> simp [patterns]
  | cons i w ih =>
    rw [patterns,mem_image]
    constructor
    · rintro ⟨⟨k,b⟩,p,rfl⟩
      obtain ⟨d,e⟩ := mem_product.mp p
      obtain ⟨ka,ki⟩ := mem_filter.mp d
      obtain ⟨ba,bw⟩ := ih.mp e
      exact ⟨by simpa using And.intro ka ba,by simp [ki,bw]⟩
    · rintro ⟨ha,hw⟩
      cases l with
      | nil => simp at hw
      | cons k b =>
        simp only [List.map_cons,List.cons.injEq] at hw
        exact ⟨(k,b),mem_product.mpr ⟨mem_filter.mpr ⟨ha k (by simp),hw.1⟩,
          ih.mpr ⟨fun x hx => ha x (List.mem_cons_of_mem _ hx),hw.2⟩⟩,rfl⟩

theorem patterns_sum (A : Finset ℕ) (c : ℕ → ι) (w : List ι) :
    (w.map (block A c)).prod = ∑ l ∈ patterns A c w, (2:ℤ)^l.sum := by
  induction w with
  | nil => simp [patterns]
  | cons i w ih =>
    rw [List.map_cons,List.prod_cons,ih,patterns,sum_image,sum_product,block,sum_mul]
    · apply sum_congr rfl
      intro k _
      rw [mul_sum]
      simp [pow_add]
    · rintro ⟨a,b⟩ _ ⟨x,y⟩ _ e
      simp at e
      simp [e]

noncomputable def slice (S : Set ℕ) (J : ℕ) : Finset ℕ := by
  classical
  exact (range J).filter (fun k => k ∈ S)

theorem slice_mem {k : ℕ} : k ∈ slice S J ↔ k<J ∧ k∈S := by
  classical
  simp [slice]

noncomputable def terms (S : Set ℕ) (c : ℕ → ι) (J : ℕ) (a : ι →₀ ℕ) : Finset (List ℕ) :=
  patterns (slice S J) c (word a)

theorem term (S : Set ℕ) (c : ℕ → ι) (J : ℕ) (a : ι →₀ ℕ) :
    ∏ i ∈ a.support, (block (slice S J) c i)^a i =
      ∑ l ∈ terms S c J a, (2:ℤ)^l.sum := by
  rw [←word_product,patterns_sum]
  rfl

theorem of_term {c : ℕ → ι} {l : List ℕ} (h : l∈terms S c J a) :
    Over S l ∧ l.length=(word a).length ∧ l.map c=word a := by
  obtain ⟨ha,e⟩ := patterns_mem.mp h
  exact ⟨fun k hk => (slice_mem.mp (ha _ hk)).2,by rw [←e,List.length_map],e⟩

#print axioms term
end ThreeCubesResearch.XS.Sparse
