import RichBasisDensity
import SchnirelmannBasis

namespace A399669.AdditiveBasis
open Finset Filter Real Topology
open scoped Classical
noncomputable section

private def augmented (R : Set ℕ) : Set ℕ := {n | n=0 ∨ n=1 ∨ n∈R}

/-- Removing virtual 0s and 1s from a list retains the genuine summands and
leaves an integer i no larger than the original length. -/
private lemma clean_list {R : Set ℕ} (l : List ℕ) (hl : ∀ x∈l,x∈augmented R) :
    ∃ t : List ℕ, ∃ i : ℕ, t.length≤l.length ∧ i≤l.length ∧
      (∀ x∈t,x∈R) ∧ t.sum+i=l.sum := by
  induction l with
  | nil => exact ⟨[],0,by simp,by simp,by simp,rfl⟩
  | cons x l ih =>
    obtain ⟨t,i,ht,hi,hR,hs⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    by_cases h : x∈R
    · exact ⟨x::t,i,by simpa using ht,by simp;omega,
        fun y hy => (List.mem_cons.1 hy).elim (fun hyx => hyx ▸ h) (hR y),by simp;omega⟩
    · have hx := hl x List.mem_cons_self
      change x=0 ∨ x=1 ∨ x∈R at hx
      have hx1 : x≤1 := by rcases hx with h0|h1|hr;omega;omega;exact (h hr).elim
      refine ⟨t,i+x,by simp;omega,by simp;omega,hR,?_⟩
      simp;omega

private lemma augment_density {R : Set ℕ} {d : ℝ} (hd : 0<d)
    (hden : ∀ᶠ n : ℕ in atTop, d*n≤prefixCount R n) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1 ∧ ∀n : ℕ, δ*n≤prefixCount (augmented R) n := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 hden
  let δ := min (min 1 d) ((B:ℝ)+1)⁻¹
  have hδ : 0<δ := lt_min (lt_min zero_lt_one hd) (by positivity)
  refine ⟨δ,hδ,(min_le_left ..).trans (min_le_left ..),?_⟩
  intro n
  rcases eq_or_ne n 0 with rfl|hn0
  · simp
  by_cases hn : B≤n
  · have h := (mul_le_mul_of_nonneg_right ((min_le_left ..).trans (min_le_right ..) : δ≤d) (Nat.cast_nonneg n)).trans (hB n hn)
    exact h.trans (Nat.cast_le.2 (card_le_card (fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1,Or.inr (Or.inr (mem_filter.1 hx).2)⟩)))
  · have hn1 : 1 ≤ prefixCount (augmented R) n := Nat.one_le_iff_ne_zero.2 (card_ne_zero.2
        ⟨1,mem_filter.2 ⟨mem_Ioc.2 ⟨by decide,Nat.one_le_iff_ne_zero.2 hn0⟩,Or.inr (Or.inl rfl)⟩⟩)
    apply le_trans _ (show (1:ℝ)≤prefixCount (augmented R) n by exact_mod_cast hn1)
    apply (mul_le_mul_of_nonneg_right (min_le_right .. : δ≤((B:ℝ)+1)⁻¹) (Nat.cast_nonneg n)).trans
    apply (inv_mul_le_iff₀ (show 0<(B:ℝ)+1 by positivity)).2
    have hh : (n:ℝ)≤B := by exact_mod_cast (show n≤B by omega)
    linarith

/-- Positive lower density and two genuine members r and ru+1 yield a bounded
additive basis using only actual members of the set. -/
theorem bounded_basis_of_residue_one {R : Set ℕ} {d : ℝ} (hd : 0<d)
    (hden : ∀ᶠ n : ℕ in atTop, d*n≤prefixCount R n) (r u : ℕ) (hr : r∈R) (hs : r*u+1∈R) :
    ∃ h M : ℕ, ∀ n : ℕ, M≤n → n∈listsFrom R h := by
  obtain ⟨δ,hδ,hδ1,hda⟩ := augment_density hd hden
  obtain ⟨K,hK⟩ := bounded_lists_of_density (A:=augmented R) (Or.inl rfl) hδ hδ1 hda
  let M := K*(r*u)
  refine ⟨K+K*u+K,M,?_⟩
  intro n hn
  obtain ⟨l,hl,hA,hls⟩ := hK (n-M)
  obtain ⟨t,i,ht,hi,hR,hts⟩ := clean_list l hA
  have hiK := hi.trans hl
  let c := (K-i)*u
  have hcount : c ≤ K*u := Nat.mul_le_mul_right _ (Nat.sub_le ..)
  have hadj : c*r+i*(r*u+1)=M+i := by
    calc
      _ = ((K-i)+i)*(r*u)+i := by dsimp [c];ring
      _ = _ := by rw [Nat.sub_add_cancel hiK]
  refine ⟨t ++ List.replicate c r ++ List.replicate i (r*u+1),?_,?_,?_⟩
  · simp only [List.length_append,List.length_replicate];omega
  · intro x hx
    simp only [List.mem_append,List.mem_replicate] at hx
    rcases hx with (ht|hr')|hs'
    · exact hR x ht
    · exact hr'.2 ▸ hr
    · exact hs'.2 ▸ hs
  · simp only [List.sum_append,List.sum_replicate,nsmul_eq_mul]
    change t.sum+c*r+i*(r*u+1)=n
    omega

private theorem rich_in_class (L m a : ℕ) (hm : 0 < m) (A : ℝ) (hA : 0≤A) :
    ∃ r : ℕ, 0<r ∧ r∈richIndices L A ∧ r ≡ a [MOD m] := by
  obtain ⟨d,hd,h⟩ := rich_indices_density L m a hm A hA
  obtain ⟨X,hX,hX0⟩ := (h.and (eventually_gt_atTop (0:ℕ))).exists
  have hh := (mul_pos hd (show 0<(X:ℝ) by exact_mod_cast hX0)).trans_le hX
  obtain ⟨r,hr⟩ := card_pos.1 (Nat.cast_pos.1 hh)
  exact ⟨r,(mem_Ioc.1 (mem_filter.1 hr).1).1,(mem_filter.1 hr).2⟩

/-- For every prescribed history L and normalized threshold A, all sufficiently
large integers are bounded-length sums of indices individually exceeding it. -/
theorem rich_indices_additive_basis (L : ℕ) (A : ℝ) (hA : 0≤A) :
    ∃ h M : ℕ, ∀ n : ℕ, M≤n → ∃ l : List ℕ, l.length≤h ∧
      (∀ j∈l,L<j ∧ A*j/(log j)^2 < ((newAcross L j).card:ℝ)) ∧ l.sum=n := by
  obtain ⟨r,hr,hrR,_⟩ := rich_in_class L 1 0 (by decide) A hA
  obtain ⟨s,hs,hsR,he⟩ := rich_in_class L r 1 hr A hA
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' hs).1 he.symm
  have hs' : r*u+1∈richIndices L A := by rwa [show r*u+1=s by omega]
  obtain ⟨d,hd,hD⟩ := rich_indices_density L 1 0 (by decide) A hA
  have hden : ∀ᶠ n : ℕ in atTop,d*n≤prefixCount (richIndices L A) n := by
    simpa [prefixCount,Nat.modEq_one] using hD
  exact bounded_basis_of_residue_one hd hden r u hrR hs'

/-- The exact A399669 counts give an additive basis of finite order even after
restricting to indices above any fixed multiple of their natural scale. -/
theorem source_rich_additive_basis (A : ℝ) (hA : 0≤A) :
    ∃ h M : ℕ, ∀ n : ℕ, M≤n → ∃ l : List ℕ, l.length≤h ∧
      (∀ j∈l,1<j ∧ A*j/(log j)^2 <
        (((range (2*j)).filter fun p => p.Prime ∧ ¬(2*j-p).Prime ∧ (2*j+2-p).Prime).card:ℝ)) ∧ l.sum=n := by
  simpa only [newAcross_one,counts] using rich_indices_additive_basis 1 A hA

end
end A399669.AdditiveBasis
#print axioms A399669.AdditiveBasis.rich_indices_additive_basis
#print axioms A399669.AdditiveBasis.source_rich_additive_basis
