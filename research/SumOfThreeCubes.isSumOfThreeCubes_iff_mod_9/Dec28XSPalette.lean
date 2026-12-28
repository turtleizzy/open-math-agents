import Dec28XSGrouped

/-! Keeping only labels recurring indefinitely among the exceptional updates. -/
namespace ThreeCubesResearch.XS.Sparse
open Finset Filter

variable {ι : Type*} {S : Set ℕ} {M : ℕ} {x y z : Digits}

theorem select (A : Finset ι) (w : ℕ → ι) (allmem : ∀ j, w j ∈ A)
    (inf : ∀ M : ℕ, ∃ j ≥ M, j+1∈S) (M₀ : ℕ) :
    ∃ M ≥ M₀, ∃ T : Finset ι, ∃ c : ℕ → T, Recurs (omitted S M) c ∧
      ∀ j ∈ omitted S M, (c j : ι)=w j := by
  classical
  let T := A.filter (fun a => ∀ m : ℕ, ∃ j ≥ m, j+1∈S ∧ w j=a)
  have good : ∀ᶠ j : ℕ in atTop, ∀ a∈A, j+1∈S → w j=a → a∈T := by
    simp only [Finset.eventually_all]
    intro a ha
    by_cases h : ∀ m : ℕ, ∃ j ≥ m, j+1∈S ∧ w j=a
    · exact Eventually.of_forall (fun _ _ _ => mem_filter.mpr ⟨ha,h⟩)
    push Not at h
    obtain ⟨m,hm⟩ := h
    exact eventually_atTop.mpr ⟨m,fun j hj s e => (hm j hj s e).elim⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp good
  let M := max m M₀
  have mem (j : ℕ) (hj : j∈omitted S M) : w j∈T :=
    hm j ((le_max_left _ _).trans hj.1) _ (allmem j) hj.2 rfl
  obtain ⟨k,hk,sk⟩ := inf M
  let c := fun j => if e : j∈omitted S M then (⟨w j,mem j e⟩ : T)
    else ⟨w k,mem k ⟨hk,sk⟩⟩
  have eq (j : ℕ) (hj : j∈omitted S M) : (c j : ι)=w j := by simp [c,hj]
  refine ⟨M,le_max_right _ _,T,c,?_,eq⟩
  intro a u
  obtain ⟨j,hj,sj,ej⟩ := (mem_filter.mp a.property).2 (max (u+1) M)
  obtain ⟨p,q⟩ := max_le_iff.mp hj
  have om : j∈omitted S M := ⟨q,sj⟩
  exact ⟨j,om,p,Subtype.ext ((eq j om).trans ej)⟩

abbrev Label := ℤ × ℤ × ℤ

theorem jump_labels (S : Set ℕ) (x y z : Digits)
    (inf : ∀ M : ℕ, ∃ j ≥ M, j+1∈S) (M₀ : ℕ) :
    ∃ M ≥ M₀, ∃ T : Finset Label, ∃ c : ℕ → T, Recurs (omitted S M) c ∧
      ∀ j ∈ omitted S M, (c j : Label)=(jump S x j,jump S y j,jump S z j) := by
  let I := Icc (-6:ℤ) 6
  apply select (I ×ˢ I ×ˢ I) _ _ inf M₀
  intro j
  have mem (u : Digits) : jump S u j ∈ I := mem_Icc.mpr (abs_le.mp (jump_bound _ _ _))
  exact mem_product.mpr ⟨mem x,mem_product.mpr ⟨mem y,mem z⟩⟩

variable [Fintype ι] [DecidableEq ι] {c : ℕ → ι} {f : ι → ℤ}

theorem combined (fc : ∀ j ∈ omitted S M, f (c j)=jump S x j) :
    x.point=origin (before S x M) f (scalar (omitted S M) c)+(regular S M x).point := by
  have eq : x.lim=(before S x M:ℤ_[2])+
      (∑ i, (f i:ℤ_[2])*(series (omitted S M) c i).lim)+(regular S M x).lim := by
    apply PadicInt.ext_of_toZModPow.mp
    intro r
    let j := max r M
    have hj : r≤j := le_max_left _ _
    have ev : PadicInt.toZModPow r x.lim=before S x j := by
      unfold before
      split
      · exact x.read (by omega)
      · exact x.read hj
    have e := congrArg (fun v : ℤ => (v:ZMod (2^r))) (grouped_sum fc (show M≤j from le_max_right _ _))
    push_cast at e
    simp only [ev,map_add,map_sum,map_mul,map_intCast,Digits.read _ hj]
    exact e
  have e := congrArg (fun v : ℤ_[2] => (v:ℚ_[2])) eq
  simp only [Digits.point,origin,scalar]
  simp only [PadicInt.coe_add, PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_intCast] at e
  exact e

#print axioms select
#print axioms combined
end ThreeCubesResearch.XS.Sparse
