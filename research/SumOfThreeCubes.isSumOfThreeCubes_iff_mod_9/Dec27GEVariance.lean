import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-! Finite variance by counting pairs of points in the same class. -/
namespace ThreeCubesResearch.Dec27GE

open Finset

section Count

variable {α β : Type} [DecidableEq α] [DecidableEq β]

def distinctHits (s : Finset α) (f : α → β) : Finset (α × α) :=
  s.offDiag.filter fun z ↦ f z.1 = f z.2

theorem hit_cauchy {s : Finset α} {t : Finset β} {f : α → β}
    (h : (s : Set α).MapsTo f t) :
    s.card^2 ≤ t.card * (s.card + (distinctHits s f).card) := by
  let u := (s ×ˢ s).filter fun z ↦ f z.1 = f z.2
  have hu : (u : Set (α × α)).MapsTo (fun z ↦ f z.1) t :=
    fun _ hz ↦ h (mem_product.mp (mem_filter.mp hz).1).1
  have hcard : u.card = s.card + (distinctHits s f).card := by
    have e : u = s.diag ∪ distinctHits s f := by
      ext ⟨x,y⟩
      simp only [u, distinctHits, mem_filter, mem_product, mem_union, mem_diag, mem_offDiag]
      grind
    have hd : Disjoint s.diag (distinctHits s f) :=
      (disjoint_diag_offDiag s).mono_right (filter_subset _ _)
    rw [e, card_union_of_disjoint hd, diag_card]
  rw [←hcard, card_eq_sum_card_fiberwise hu, card_eq_sum_card_fiberwise h]
  let n := fun i ↦ (s.filter fun x ↦ f x = i).card
  have e (i : β) : (u.filter fun z ↦ f z.1 = i).card = n i ^ 2 := by
    let a := s.filter fun x ↦ f x = i
    have eu : (u.filter fun z ↦ f z.1 = i) = a ×ˢ a := by
      ext ⟨x,y⟩
      simp only [u, a, mem_filter, mem_product]
      grind
    rw [eu, card_product]
    exact (sq _).symm
  simp_rw [e]
  simpa [n] using sum_mul_sq_le_sq_mul_sq t (fun _ ↦ (1 : ℕ)) n

end Count

variable {p m : ℕ} [Fact p.Prime]

def points (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  (univ.erase 0).erase 1

lemma mem_points {x : ZMod p} : x ∈ points p ↔ x ≠ 0 ∧ x ≠ 1 := by
  simp [points, and_comm]

lemma points_card : (points p).card = p-2 := by
  rw [points, card_erase_of_mem (by simp), card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  omega

def rootsOne (p m : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.filter fun x ↦ x^m = 1

lemma mem_rootsOne {x : ZMod p} : x ∈ rootsOne p m ↔ x^m = 1 := by
  simp [rootsOne]

open Polynomial in
lemma rootsOne_card (hm : 0 < m) : (rootsOne p m).card ≤ m := by
  have h : (rootsOne p m).val ⊆ (X^m-1 : (ZMod p)[X]).roots := by
    intro x hx
    have he := mem_rootsOne.mp (show x ∈ rootsOne p m from hx)
    rw [mem_roots', IsRoot]
    refine ⟨?_, by simp [he]⟩
    intro hzero
    have h := congrArg (eval (0 : ZMod p)) hzero
    simp [zero_pow hm.ne'] at h
  refine (card_le_degree_of_subset_roots h).trans ?_
  exact (natDegree_sub_le ..).trans (by simp)

def pairKey (m : ℕ) (x : ZMod p) := (x^m, (1-x)^m)

def ratios (z : ZMod p × ZMod p) := (z.1/z.2, (1-z.1)/(1-z.2))

lemma ratio_decode {x y : ZMod p} (hy : y ∈ points p) (hne : x ≠ y) :
    let w := ratios (x,y)
    w.1 * y = x ∧ (w.1-w.2)*y = 1-w.2 ∧ w.1 ≠ w.2 := by
  obtain ⟨hy0,hy1⟩ := mem_points.mp hy
  have ha := div_mul_cancel₀ x hy0
  have hb := div_mul_cancel₀ (1-x) (sub_ne_zero.mpr (Ne.symm hy1))
  have hc : (x/y - (1-x)/(1-y))*y = 1-(1-x)/(1-y) := by
    linear_combination ha + hb
  refine ⟨ha,hc,?_⟩
  change x/y ≠ (1-x)/(1-y)
  intro hj
  rw [←hj, sub_self, zero_mul] at hc
  have hh : x/y = 1 := (sub_eq_zero.mp hc.symm).symm
  exact hne ((div_eq_one_iff_eq hy0).mp hh)

lemma ratios_inj : Set.InjOn (ratios (p := p)) ((points p).offDiag : Set _) := by
  rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv he
  obtain ⟨_,hy,hne⟩ := mem_offDiag.mp hxy
  obtain ⟨_,hv,hne'⟩ := mem_offDiag.mp huv
  obtain ⟨ha,hb,hc⟩ := ratio_decode hy hne
  obtain ⟨hd,hf,_⟩ := ratio_decode hv hne'
  rw [he] at ha hb hc
  have hey : y = v := mul_left_cancel₀ (sub_ne_zero.mpr hc) (hb.trans hf.symm)
  rw [hey] at ha
  exact Prod.ext (ha.symm.trans hd) hey

lemma ratios_mem {z : ZMod p × ZMod p} (h : z ∈ distinctHits (points p) (pairKey m)) :
    ratios z ∈ ((rootsOne p m).erase 1).offDiag := by
  obtain ⟨hz,hkey⟩ := mem_filter.mp h
  obtain ⟨_,hy,hne⟩ := mem_offDiag.mp hz
  obtain ⟨hy0,hy1⟩ := mem_points.mp hy
  have hny := sub_ne_zero.mpr (Ne.symm hy1)
  have h1 : z.1^m = z.2^m := congrArg Prod.fst hkey
  have h2 : (1-z.1)^m = (1-z.2)^m := congrArg Prod.snd hkey
  refine mem_offDiag.mpr ⟨mem_erase.mpr ⟨?_, mem_rootsOne.mpr ?_⟩,
    mem_erase.mpr ⟨?_, mem_rootsOne.mpr ?_⟩, (ratio_decode hy hne).2.2⟩
  · exact fun e ↦ hne ((div_eq_one_iff_eq hy0).mp e)
  · simp only [ratios, div_pow, h1, div_self (pow_ne_zero _ hy0)]
  · exact fun e ↦ hne (sub_right_injective ((div_eq_one_iff_eq hny).mp e))
  · simp only [ratios, div_pow, h2, div_self (pow_ne_zero _ hny)]

theorem hit_bound (hm : 0 < m) :
    (distinctHits (points p) (pairKey m)).card ≤ (m-1)*(m-2) := by
  have hi : (distinctHits (points p) (pairKey m)).card ≤
      ((rootsOne p m).erase 1).offDiag.card :=
    card_le_card_of_injOn ratios (fun _ h ↦ ratios_mem h)
      (ratios_inj.mono (filter_subset _ _))
  have h1 : (1 : ZMod p) ∈ rootsOne p m := mem_rootsOne.mpr (one_pow _)
  rw [offDiag_card, ← Nat.mul_sub_one, card_erase_of_mem h1] at hi
  have hr := rootsOne_card (p := p) hm
  exact hi.trans (Nat.mul_le_mul (by omega) (by omega))

#print axioms hit_cauchy
#print axioms hit_bound

end ThreeCubesResearch.Dec27GE
