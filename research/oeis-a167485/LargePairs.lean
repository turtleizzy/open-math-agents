import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

namespace A167485

open Finset

private theorem inc_gap {c : ℕ} (f : Fin c → ℕ) (hf : StrictMono f) (i : Fin c) :
    ∀ k (hk : i.val+k<c), f i+k ≤ f ⟨i.val+k,hk⟩ := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have hk' : i.val+k<c := by omega
    have hlt := hf (show (⟨i.val+k,hk'⟩ : Fin c) < ⟨i.val+(k+1),hk⟩ by exact Nat.lt_succ_self _)
    exact (Nat.succ_le_succ (ih hk')).trans hlt

theorem large_pairs (Q : Finset ℕ) (X K d J : ℕ) (hK : 0<K) (hd : 0<d)
    (bound : ∀ p ∈ Q, p ≤ X) (capacity : d*(X/d/K+1)*(2*J) ≤ Q.card) :
    ∃ lo hi v : Fin J → ℕ,
      Function.Injective lo ∧ Function.Injective hi ∧
      Disjoint (univ.image lo) (univ.image hi) ∧
      (∀ i, lo i ∈ Q ∧ hi i ∈ Q ∧ hi i = lo i+d*v i ∧ J ≤ v i ∧ v i ≤ K) := by
  classical
  let bins := (range d) ×ˢ (range (X/d/K+1))
  let classify (p : ℕ) := (p%d,p/d/K)
  have maps (p : ℕ) (hp : p ∈ Q) : classify p ∈ bins := by
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd), mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.div_le_div_right (bound p hp))))⟩
  have hbins : bins.Nonempty := ⟨(0,0),by simp [bins,hd]⟩
  obtain ⟨y,_,hcount⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to maps hbins
    (show bins.card*(2*J) ≤ Q.card by simpa [bins] using capacity)
  let C := Q.filter (fun p => classify p = y)
  let atIdx := C.orderEmbOfFin rfl
  have mem (i : Fin C.card) : atIdx i ∈ C := C.orderEmbOfFin_mem rfl i
  have rem (i : Fin C.card) : atIdx i % d = y.1 := congrArg Prod.fst (mem_filter.mp (mem i)).2
  have div (i : Fin C.card) : atIdx i / d / K = y.2 := congrArg Prod.snd (mem_filter.mp (mem i)).2
  let den (i : Fin C.card) := atIdx i/d
  have hden : StrictMono den := by
    intro i j hij
    have hlt := atIdx.strictMono hij
    have hle : den i ≤ den j := Nat.div_le_div_right hlt.le
    refine lt_of_le_of_ne hle fun eq => hlt.ne ?_
    have a := Nat.div_add_mod (atIdx i) d
    have b := Nat.div_add_mod (atIdx j) d
    change atIdx i/d = atIdx j/d at eq
    rw [eq, rem i] at a
    rw [rem j] at b
    omega
  have hc : 2*J ≤ C.card := hcount
  let left (i : Fin J) : Fin C.card := ⟨i.val,by omega⟩
  let right (i : Fin J) : Fin C.card := ⟨i.val+J,by omega⟩
  let lo (i : Fin J) := atIdx (left i)
  let hi (i : Fin J) := atIdx (right i)
  let v (i : Fin J) := den (right i)-den (left i)
  refine ⟨lo,hi,v, (atIdx.injective.comp ?_), (atIdx.injective.comp ?_), ?_, ?_⟩
  · exact fun a b h => Fin.ext (congrArg (fun z : Fin C.card => z.val) h)
  · intro a b h
    have h' := congrArg Fin.val h
    exact Fin.ext (Nat.add_right_cancel h')
  · apply disjoint_left.mpr
    intro z hz1 hz2
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz1
    obtain ⟨j,_,he⟩ := mem_image.mp hz2
    have his := congrArg Fin.val (atIdx.injective he)
    change j.val+J=i.val at his
    omega
  · intro i
    refine ⟨(mem_filter.mp (mem _)).1,(mem_filter.mp (mem _)).1,?_⟩
    have hgap := inc_gap den hden (left i) J (show i.val+J<C.card by omega)
    change den (left i)+J ≤ den (right i) at hgap
    have hdif : den (left i)+v i = den (right i) := by dsimp [v]; omega
    have multiply := congrArg (d*·) hdif
    rw [Nat.mul_add] at multiply
    have al := Nat.div_add_mod (lo i) d
    have ar := Nat.div_add_mod (hi i) d
    change d*den (left i)+lo i%d = lo i at al
    change d*den (right i)+hi i%d = hi i at ar
    have al' : lo i%d=y.1 := rem _
    have ar' : hi i%d=y.1 := rem _
    have kl := Nat.div_add_mod (den (left i)) K
    have kr := Nat.div_add_mod (den (right i)) K
    have kl' : den (left i)/K=y.2 := div _
    have kr' : den (right i)/K=y.2 := div _
    rw [kl'] at kl
    rw [kr'] at kr
    have klmod := Nat.mod_lt (den (left i)) hK
    have krmod := Nat.mod_lt (den (right i)) hK
    exact ⟨by omega,by omega,by omega⟩

end A167485
