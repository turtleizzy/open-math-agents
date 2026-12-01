import Mathlib

namespace A399669.AdditiveBasis
open Finset Filter Topology
open scoped Classical Pointwise
noncomputable section

/-- Number of positive elements of A through n. -/
def prefixCount (A : Set ℕ) (n : ℕ) : ℕ := ((Ioc 0 n).filter (· ∈ A)).card

private lemma prefix_split (A : Set ℕ) {u n : ℕ} (hu : u≤n) :
    prefixCount A n = prefixCount A u+((Ioc u n).filter (· ∈ A)).card := by
  unfold prefixCount
  have he : (Ioc 0 n).filter (· ∈ A) = (Ioc 0 u).filter (· ∈ A) ∪ (Ioc u n).filter (· ∈ A) := by
    ext i
    simp only [mem_filter,mem_Ioc,mem_union]
    by_cases hi : i∈A <;> simp_all only [and_true,and_false,or_false];omega
  rw [he,card_union_of_disjoint (by
    apply disjoint_left.2
    intro x h h'
    have := (mem_Ioc.1 (mem_filter.1 h).1).2
    have := (mem_Ioc.1 (mem_filter.1 h').1).1
    omega)]

private lemma prefix_succ (A : Set ℕ) (n : ℕ) (h : n+1∈A) :
    prefixCount A (n+1)=prefixCount A n+1 := by
  rw [prefix_split A (Nat.le_succ n)]
  simp only [Nat.Ioc_succ_singleton,filter_singleton,if_pos h,card_singleton]

/-- The finite gap-filling inequality behind Schnirelmann's sumset theorem. -/
theorem prefix_add (A B : Set ℕ) (ha : 0∈A) (hb : 0∈B) (δ : ℝ)
    (hB : ∀ n : ℕ, δ*n ≤ prefixCount B n) (n : ℕ) :
    (prefixCount A n:ℝ)+δ*((n:ℝ)-prefixCount A n) ≤ prefixCount (A+B) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|m
    · simp [prefixCount]
    by_cases hm : m+1∈A
    · have hab : m+1∈A+B := ⟨m+1,hm,0,hb,by simp⟩
      rw [prefix_succ A m hm,prefix_succ (A+B) m hab]
      push_cast
      linarith [ih m (by omega)]
    · let S := (Icc 0 m).filter (· ∈ A)
      have h0 : 0∈S := mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl,Nat.zero_le _⟩,ha⟩
      let a := S.max' ⟨0,h0⟩
      have hsa : a∈S := max'_mem ..
      have ham := (mem_Icc.1 (mem_filter.1 hsa).1).2
      have haA := (mem_filter.1 hsa).2
      have hsplit := prefix_split A (show a ≤ m+1 by omega)
      have he : ((Ioc a (m+1)).filter (· ∈ A))=∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro j hj
        obtain ⟨hj,hjA⟩ := mem_filter.1 hj
        obtain ⟨haj,hjm⟩ := mem_Ioc.1 hj
        have hj' : j ≤ m := by by_contra! h;exact hm (by rwa [show m+1=j by omega])
        have hjS : j∈S := mem_filter.2 ⟨mem_Icc.2 ⟨Nat.zero_le _,hj'⟩,hjA⟩
        exact (Finset.le_max' S j hjS).not_gt haj
      simp only [he,card_empty,add_zero] at hsplit
      have hfill : prefixCount B (m+1-a) ≤ ((Ioc a (m+1)).filter (· ∈ A+B)).card := by
        apply card_le_card_of_injOn (fun i => a+i)
        · intro i hi
          obtain ⟨hir,hiB⟩ := mem_filter.1 hi
          obtain ⟨h1,h2⟩ := mem_Ioc.1 hir
          exact mem_filter.2 ⟨mem_Ioc.2 ⟨show a<a+i by omega,show a+i ≤ m+1 by omega⟩,⟨a,haA,i,hiB,rfl⟩⟩
        · intro i _ j _ he
          exact Nat.add_left_cancel he
      have h := hB (m+1-a)
      rw [Nat.cast_sub (by omega : a ≤ m+1)] at h
      rw [hsplit,prefix_split (A+B) (show a ≤ m+1 by omega)]
      push_cast at *
      linarith [ih a (by omega),show (prefixCount B (m+1-a):ℝ) ≤ ((Ioc a (m+1)).filter (· ∈ A+B)).card by exact_mod_cast hfill]

def listsFrom (A : Set ℕ) (k : ℕ) : Set ℕ :=
  {n | ∃ s : List ℕ, s.length≤k ∧ (∀ x∈s,x∈A) ∧ s.sum=n}

private theorem zero_from (A : Set ℕ) (k : ℕ) : 0∈listsFrom A k := ⟨[],by simp,by simp,rfl⟩

private theorem add_lists {A : Set ℕ} {k h : ℕ} :
    listsFrom A k + listsFrom A h ⊆ listsFrom A (k+h) := by
  rintro n ⟨x,⟨s,hs,hsA,rfl⟩,y,⟨t,ht,htA,rfl⟩,rfl⟩
  exact ⟨s++t,by simpa using Nat.add_le_add hs ht,fun i hi => (List.mem_append.1 hi).elim (hsA i) (htA i),by simp⟩

private theorem prefix_mono {A B : Set ℕ} (h : A ⊆ B) (n : ℕ) : prefixCount A n ≤ prefixCount B n :=
  card_le_card (fun _ hi => mem_filter.2 ⟨(mem_filter.1 hi).1,h (mem_filter.1 hi).2⟩)

theorem bounded_lists_of_density {A : Set ℕ} (ha : 0∈A) {δ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1)
    (hA : ∀n : ℕ, δ*n≤prefixCount A n) : ∃ K : ℕ, ∀n : ℕ, n∈listsFrom A K := by
  have hdens (k n : ℕ) : (1-(1-δ)^k)*n ≤ prefixCount (listsFrom A k) n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsum := prefix_add (listsFrom A k) A (zero_from ..) ha δ hA n
      have hsub : listsFrom A k+A ⊆ listsFrom A (k+1) := by
        rintro z ⟨s,hs,t,ht,rfl⟩
        exact add_lists ⟨s,hs,t,⟨[t],by simp,by simpa,rfl⟩,rfl⟩
      have hmono : (prefixCount (listsFrom A k+A) n:ℝ) ≤ prefixCount (listsFrom A (k+1)) n := by exact_mod_cast prefix_mono hsub n
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.2 hδ1)]
  obtain ⟨K,hK⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hδ1) (by linarith : 1-δ<1)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).exists
  let S := listsFrom A K
  have hS : 1/2 ≤ schnirelmannDensity S := le_schnirelmannDensity_iff.2 (fun n hn => by
    apply (le_div_iff₀ (by exact_mod_cast hn)).2
    apply (mul_le_mul_of_nonneg_right (show 1/2≤1-(1-δ)^K by linarith) (by positivity)).trans (hdens K n))
  have hfull := add_eq_univ_of_one_le_schirelmannDensity_add_schnirelmannDensity (A:=S) (B:=S)
    (zero_from ..) (zero_from ..) (by linarith)
  exact ⟨K+K,fun n => add_lists (show n∈S+S by rw [hfull];trivial)⟩

end
end A399669.AdditiveBasis
#print axioms A399669.AdditiveBasis.bounded_lists_of_density
