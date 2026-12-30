import Dec30SCritClasses

/-! Parameter conditions and labels for one finite switching argument. -/
namespace ThreeCubesResearch.SCrit
open Stride FX.Mesh Finset _root_.ThreeCubesResearch.SCrit.Count
open scoped Classical

variable {P u v : Vec} {m g H : ℤ} {L : Vec → Prop} {S x t : Bits} {b : Sizes}

theorem Gap.mono (h : Gap L u g) (s : H ≤ g) : Gap L u H :=
  ⟨h.toFirst,fun y hy n =>
    (mul_le_mul_of_nonneg_right s (sz_nonneg _)).trans (h.apart y hy n)⟩

/-- Choose a shortest vector, preferring a witness to the stated gap. -/
noncomputable def pick (L : Vec → Prop) (g : ℤ) : Vec :=
  if h : ∃ u, Gap L u g then Classical.choose h
  else if e : ∃ u, First L u then Classical.choose e else 0

theorem pick_gap (h : ∃ u, Gap L u g) : Gap L (pick L g) g := by
  unfold pick
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem pick_first (h : ∃ u, First L u) (g : ℤ) : First L (pick L g) := by
  by_cases k : ∃ v, Gap L v g
  · exact (pick_gap k).toFirst
  unfold pick
  rw [dif_neg k,dif_pos h]
  exact Classical.choose_spec h

def modulus (m : ℤ) (x : Bits) := m * mult x

theorem modulus_up (m : ℤ) (d : Disjoint x t) :
    modulus m (x ∪ t) = modulus m x * mult t := by
  unfold modulus mult
  rw [prod_union d,mul_assoc]

theorem modulus_down (m : ℤ) (h : t ⊆ x) :
    modulus m x = modulus m (x \ t) * mult t := by
  have e := modulus_up m (show Disjoint (x \ t) t from
    disjoint_left.mpr (fun _ hp => (mem_sdiff.mp hp).2))
  rw [sdiff_union_of_subset h] at e
  exact e

/-- The arithmetic inequalities corresponding to the three flip counts. -/
structure Frame (P : Vec) (m : ℤ) (S : Bits) (b : Sizes) (g H : ℤ) : Prop where
  base : 0 < m
  primes : Primes S
  unit : UnitAt P (modulus m S)
  high : 0 < H
  weak : ∀ t ⊆ S, #t = b.t → 64*H^3 ≤ mult t
  strong : ∀ t ⊆ S, #t = b.j → H ≤ mult t*(g-1)
  retain : ∀ t ⊆ S, #t = b.k → mult t < g

theorem Frame.pos (a : Frame P m S b g H) (hx : x ⊆ S) : 0 < modulus m x :=
  mul_pos a.base (a.primes.sub hx).pos

theorem Frame.prim (a : Frame P m S b g H) (hx : x ⊆ S) :
    UnitAt P (modulus m x) :=
  a.unit.down (mul_dvd_mul_left m (prod_dvd_prod_of_subset x S _ hx))

theorem Frame.ray (a : Frame P m S b g H) (hx : x ⊆ S) :
    First (Ray P (modulus m x)) (pick (Ray P (modulus m x)) g) :=
  pick_first (first_both _ (a.pos hx)).1 g

theorem Frame.tan (a : Frame P m S b g H) (hx : x ⊆ S) :
    First (Tan P (modulus m x)) (pick (Tan P (modulus m x)) g) :=
  pick_first (first_both _ (a.pos hx)).2 g

noncomputable def tail (P : Vec) (m : ℤ) (S : Bits) (g : ℤ) :=
  S.powerset.filter fun x => Large P (modulus m x) g

noncomputable def rightSide (P : Vec) (m : ℤ) (S : Bits) (g : ℤ) :=
  S.powerset.filter fun x => ∃ u, Gap (Tan P (modulus m (S \ x))) u g

noncomputable def leftSide (P : Vec) (m : ℤ) (S : Bits) (g : ℤ) :=
  S.powerset.filter fun x => ∃ u, Gap (Ray P (modulus m x)) u g

noncomputable def rightTail (P : Vec) (m : ℤ) (S : Bits) (H : ℤ) :=
  S.powerset.filter fun x => Large P (modulus m (S \ x)) H

theorem mem_left : x ∈ leftSide P m S g ↔
    x ⊆ S ∧ Gap (Ray P (modulus m x)) (pick (Ray P (modulus m x)) g) g := by
  rw [leftSide,mem_filter,mem_powerset]
  exact and_congr_right fun _ => ⟨pick_gap,fun h => ⟨_,h⟩⟩

theorem mem_right : x ∈ rightSide P m S g ↔
    x ⊆ S ∧ Gap (Tan P (modulus m (S \ x))) (pick (Tan P (modulus m (S \ x))) g) g := by
  rw [rightSide,mem_filter,mem_powerset]
  exact and_congr_right fun _ => ⟨pick_gap,fun h => ⟨_,h⟩⟩

theorem mem_tail : x ∈ tail P m S H ↔ x ⊆ S ∧ Large P (modulus m x) H := by
  rw [tail,mem_filter,mem_powerset]

theorem mem_right_tail : x ∈ rightTail P m S H ↔
    x ⊆ S ∧ Large P (modulus m (S \ x)) H := by
  rw [rightTail,mem_filter,mem_powerset]

#print axioms Gap.mono
#print axioms pick_gap
#print axioms pick_first
#print axioms Frame.prim
#print axioms mem_left
#print axioms mem_right

end ThreeCubesResearch.SCrit
