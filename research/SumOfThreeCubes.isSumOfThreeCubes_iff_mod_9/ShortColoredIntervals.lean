import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-! An interval with many selected integers contains a short subinterval
with many of one color. Dense subintervals contain disjoint pairs sharing
one sum. All constants are explicit. -/
namespace ThreeCubesResearch.ShortColoredIntervals
open Finset

theorem block (A : Finset ℕ) (X D M h : ℕ) (dp : 0<D) (mp : 0<M) (hp : 0<h)
    (color : ℕ → Fin M) (top : ∀p∈A,p≤2*X) (dense : X≤D*A.card)
    (large : 4*D*M*h≤X) :
    ∃ (s : ℕ) (c : Fin M) (B : Finset ℕ), B⊆A ∧ h≤B.card ∧
      ∀p∈B, s≤p ∧ p<s+4*D*M*h ∧ color p=c := by
  let W := 4*D*M*h
  let R := 2*X/W+1
  have wp : 0<W := by dsimp [W];positivity
  let f (p : ℕ) := (p/W,color p)
  let classes := range R ×ˢ (univ : Finset (Fin M))
  have range_f (p) (ha : p∈A) : f p∈classes := mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (top p ha))),mem_univ _⟩
  have occ : classes.Nonempty := ⟨(0,⟨0,mp⟩),mem_product.mpr ⟨mem_range.mpr (Nat.zero_lt_succ _),mem_univ _⟩⟩
  have boundW : R*W≤3*X := by
    have hq := Nat.div_mul_le_self (2*X) W
    dsimp only [R];rw [Nat.add_mul,one_mul]
    change W≤X at large
    omega
  have census : classes.card*h≤A.card := by
    simp only [classes,card_product,card_range,card_univ,Fintype.card_fin]
    apply (Nat.mul_le_mul_left_iff (by positivity : 0<4*D)).mp
    calc 4*D*(R*M*h)=R*W := by dsimp [W];ring
         _ ≤ 3*X := boundW
         _ ≤ 4*D*A.card := by nlinarith only [dense,Nat.zero_le X]
  obtain ⟨v,_,size⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to range_f occ census
  let B := A.filter (fun p => f p=v)
  refine ⟨v.1*W,v.2,B,filter_subset ..,size,?_⟩
  intro p hp'
  have eq := (mem_filter.mp hp').2
  have cl : p/W=v.1 := congrArg Prod.fst eq
  have col : color p=v.2 := congrArg Prod.snd eq
  have qr := Nat.div_add_mod' p W
  rw [cl] at qr
  have rm := Nat.mod_lt p wp
  change v.1*W≤p ∧ p<v.1*W+W ∧ _
  exact ⟨by omega,by omega,col⟩

/-- Distinct two-element sets with the same sum are disjoint. -/
theorem pairs_disjoint {a b : Finset ℕ} (ca : a.card=2) (cb : b.card=2)
    (same : ∑p∈a,p=∑p∈b,p) (ne : a≠b) : Disjoint a b := by
  rw [Finset.disjoint_left]
  intro x ax bx
  have a1 : (a.erase x).card=1 := by rw [card_erase_of_mem ax,ca]
  have b1 : (b.erase x).card=1 := by rw [card_erase_of_mem bx,cb]
  obtain ⟨u,hu⟩ := card_eq_one.mp a1
  obtain ⟨v,hv⟩ := card_eq_one.mp b1
  have ea := sum_erase_add a id ax
  have eb := sum_erase_add b id bx
  simp only [hu,hv,sum_singleton,id_eq] at ea eb
  have eq : u=v := by omega
  apply ne
  rw [←insert_erase ax,←insert_erase bx,hu,hv,eq]

theorem equal_sums (A : Finset ℕ) (s W k : ℕ) (wp : 0<W)
    (bound : ∀p∈A,s≤p ∧ p<s+W) (many : 2*W*k≤A.card.choose 2) :
    ∃ S : ℕ, ∃ F : Finset (Finset ℕ), k≤F.card ∧
      (∀t∈F,t⊆A ∧ t.card=2 ∧ ∑p∈t,p=S) ∧
      ∀t∈F,∀u∈F,t≠u → Disjoint t u := by
  let f (t : Finset ℕ) := ∑p∈t,p
  let vals := Ico (2*s) (2*(s+W))
  have maps (t) (ht : t∈A.powersetCard 2) : f t∈vals := by
    obtain ⟨sub,card⟩ := mem_powersetCard.mp ht
    obtain ⟨x,y,diff,rfl⟩ := Finset.card_eq_two.mp card
    have xb := bound x (sub (by simp))
    have yb := bound y (sub (by simp))
    simp only [f,sum_insert (by simpa using diff : x∉({y}:Finset ℕ)),sum_singleton]
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have vc : vals.card=2*W := by simp [vals,Nat.mul_add]
  have vn : vals.Nonempty := card_pos.mp (vc ▸ (by omega : 0<2*W))
  have size : vals.card*k≤(A.powersetCard 2).card := by rwa [vc,card_powersetCard]
  obtain ⟨S,_,hs⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to maps vn size
  let F := (A.powersetCard 2).filter (fun t => f t=S)
  have data (t) (ht : t∈F) : t⊆A ∧ t.card=2 ∧ ∑p∈t,p=S := by
    obtain ⟨pair,sm⟩ := mem_filter.mp ht
    obtain ⟨sub,card⟩ := mem_powersetCard.mp pair
    exact ⟨sub,card,sm⟩
  refine ⟨S,F,hs,data,?_⟩
  intro t ht u hu ne
  exact pairs_disjoint (data t ht).2.1 (data u hu).2.1
    ((data t ht).2.2.trans (data u hu).2.2.symm) ne

#print axioms block
#print axioms equal_sums
end ThreeCubesResearch.ShortColoredIntervals
