import Dec30HAGridMod
import Dec30HAChoice
import Dec30LCHit

/-! Choosing the corner primes from pairwise disjoint denominator supports. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Grid LC
variable {L : ℕ} {x y : Point} {X Y V W : Vec} {p : ℕ → Table}

variable {f : ℕ → Anchor n}

structure PoleGrid (m : ℕ) (f : ℕ → Anchor n) (p : ℕ → Table) : Prop where
  sep : DisjointPoles f
  prime : ∀ i < m, Primes m (p i)
  poles : ∀ i < m, ∀ s ∈ corners m, p i s ∣ (f i).D.natAbs
  inj : ∀ i < m, Set.InjOn (p i) ↑(corners m)

theorem PoleGrid.foreign (h : PoleGrid m f p) (v : i < m) (u : i ≠ j) (L) (x y : Point) :
    (f j).D.natAbs.Coprime (block m L (p i) x y) := by
  apply Nat.Coprime.prod_right
  intro s w
  exact (Nat.Coprime.of_dvd_right (h.poles i v s w) (h.sep (Ne.symm u))).pow_right _

theorem PoleGrid.good (h : PoleGrid m f p) : GoodGrid m p := by
  refine ⟨h.prime,?_⟩
  intro i u j v s a t b e l
  by_cases z : i=j
  · subst j; exact e (h.inj i u a b l)
  have k := Nat.Coprime.of_dvd_left (h.poles i u s a) (h.sep z)
  have q := h.poles j v t b
  rw [←l] at q
  exact (h.prime i u s a).coprime_iff_not_dvd.mp k q

def outer (m L : ℕ) (p : ℕ → Table) (i : ℕ) (x y : Point) :=
  ∏ j ∈ (range m).erase i,block m L (p j) x y

theorem PoleGrid.split (h : PoleGrid m f p) (u : i < m) (L) (x y : Point) :
    Cut (f i).D (modGrid m L p x y) (outer m L p i x y) (block m L (p i) x y) := by
  refine ⟨?_,?_,(h.prime i u).pos L x y,?_,?_⟩
  · exact prod_erase_mul _ _ (mem_range.mpr u)
  · exact prod_pos fun j s => (h.prime j (mem_range.mp (mem_erase.mp s).2)).pos L x y
  · rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    apply Nat.Coprime.prod_right
    intro j s
    obtain ⟨k,v⟩ := mem_erase.mp s
    exact h.foreign (mem_range.mp v) k L x y
  let e (s) := Nat.log (p i s) (2^(weight m L x y s))
  refine ⟨∑ s ∈ corners m,e s,?_⟩
  rw [Int.natCast_dvd,Int.natAbs_pow,←prod_pow_eq_pow_sum]
  apply prod_dvd_prod_of_dvd
  intro s v
  exact pow_dvd_pow_of_dvd (h.poles i u s v) (e s)

theorem PoleGrid.large (h : PoleGrid m f p) (u : i < m) (s : Near m x y) :
    2^L ≤ cost m p * block m L (p i) x y := by
  have c : overhead m (p i) ∣ cost m p := dvd_prod_of_mem _ (mem_range.mpr u)
  exact ((h.prime i u).lower s).trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd h.good.cost_pos c))

theorem PoleGrid.wide (h : PoleGrid m f p) (u : i < m) (s : Near m x y) :
    (2^L)^(m-1) ≤ cost m p * outer m L p i x y := by
  have l := h.good.lower (L:=L) s
  rw [←(h.split u L x y).eq,←mul_assoc] at l
  have e := Nat.le_of_dvd ((h.prime i u).pos L x x) (block_dvd m L (p i) x y)
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos L)
  rw [←pow_succ,Nat.sub_add_cancel (show 1 ≤ m by omega)]
  exact l.trans (Nat.mul_le_mul_left _ (e.trans (block_upper ..)))

#print axioms PoleGrid.split
#print axioms PoleGrid.large
#print axioms PoleGrid.wide

end
end ThreeCubesResearch.HA
