import Dec30HAPoleSharp

/-! A weaker corner condition suffices at multiple anchors. Each crossing only needs one foreign block to change. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Grid LC
variable {L : ℕ} {x y : Point} {X Y V W : Vec} {p : ℕ → Table}

variable {f : ℕ → Anchor n}
structure Twin (m : ℕ) (f : ℕ → Anchor n) (p : ℕ → Table) : Prop where
  sep : DisjointPoles f
  prime : ∀ i < m, Primes m (p i)
  poles : ∀ i < m, ∀ s ∈ corners m, p i s ∣ (f i).D.natAbs
  cover : ∀ i < m, ∃ j < m, j ≠ i ∧
    ∀ s ∈ corners m, ∀ t ∈ corners m, i ∉ s → i ∈ t → p j s ≠ p j t

theorem Twin.foreign (h : Twin m f p) (v : i < m) (u : i ≠ j) (L) (x y : Point) :
    (f j).D.natAbs.Coprime (block m L (p i) x y) := by
  apply Nat.Coprime.prod_right
  intro s w
  exact (Nat.Coprime.of_dvd_right (h.poles i v s w) (h.sep (Ne.symm u))).pow_right _


theorem Twin.cost_pos (h : Twin m f p) : 0 < cost m p :=
  prod_pos fun _ e => (h.prime _ (mem_range.mp e)).overhead

theorem Twin.pos (h : Twin m f p) (L : ℕ) (x y : Point) : 0 < modGrid m L p x y :=
  prod_pos fun _ e => (h.prime _ (mem_range.mp e)).pos L x y

theorem Twin.lower (h : Twin m f p) (e : Near m x y) :
    (2^L)^m ≤ cost m p * modGrid m L p x y := by
  unfold Grid.cost modGrid
  rw [←prod_mul_distrib]
  have l : (2^L)^m = ∏ _ ∈ range m,(2:ℕ)^L := by simp
  rw [l]
  exact prod_le_prod' fun _ t => (h.prime _ (mem_range.mp t)).lower e

theorem Twin.split (h : Twin m f p) (u : i < m) (L) (x y : Point) :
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

theorem Twin.large (h : Twin m f p) (u : i < m) (s : Near m x y) :
    2^L ≤ cost m p * block m L (p i) x y := by
  have c : overhead m (p i) ∣ cost m p := dvd_prod_of_mem _ (mem_range.mpr u)
  exact ((h.prime i u).lower s).trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd h.cost_pos c))

theorem Twin.wide (h : Twin m f p) (u : i < m) (s : Near m x y) :
    (2^L)^(m-1) ≤ cost m p * outer m L p i x y := by
  have l := h.lower (L:=L) s
  rw [←(h.split u L x y).eq,←mul_assoc] at l
  have e := Nat.le_of_dvd ((h.prime i u).pos L x x) (block_dvd m L (p i) x y)
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos L)
  rw [←pow_succ,Nat.sub_add_cancel (show 1 ≤ m by omega)]
  exact l.trans (Nat.mul_le_mul_left _ (e.trans (block_upper ..)))


def prev (m j : ℕ) := if j=0 then m-1 else j-1

theorem prev_onto (d : 2 ≤ m) (u : i < m) : ∃ j < m,j ≠ i ∧ prev m j=i := by
  by_cases z : i+1 < m
  · exact ⟨i+1,z,by omega,by simp [prev]⟩
  exact ⟨0,by omega,by omega,by unfold prev;split <;> omega⟩

theorem twin_grid (d : 2 ≤ m) (h : DisjointPoles f) (l : ∀ i < m,Rich (f i).D 2) :
    ∃ p : ℕ → Table,Twin m f p := by
  choose! t a b c using fun i (u : i < m) => (l i u).table (m:=1)
  let side (j : ℕ) (s : Finset ℕ) : Finset ℕ := if prev m j ∈ s then {0} else ∅
  have e (j) (s) : side j s ∈ corners 1 := by
    unfold side corners
    split <;> simp
  refine ⟨fun j s => t j (side j s),h,fun i u s _ => a i u _ (e i s),
    fun i u s _ => b i u _ (e i s),?_⟩
  intro i u
  obtain ⟨j,k,r,s⟩ := prev_onto d u
  refine ⟨j,k,r,?_⟩
  intro v _ w _ y z q
  have v' := c j k (e j v) (e j w) q
  simp [side,s,y,z] at v'


theorem Twin.away (h : Twin m f p) (u : i < m) (a : x i = 0) (b : y i = L) :
    ∃ d : ℕ,d ∣ outer m L p i y y ∧ (modGrid m L p x x).Coprime d ∧ 2^L ≤ cost m p*d := by
  obtain ⟨j,v,nj,e⟩ := h.cover i u
  refine ⟨block m L (p j) y y,dvd_prod_of_mem _ (mem_erase.mpr ⟨nj,mem_range.mpr v⟩),
    ?_,h.large v (identical y m)⟩
  apply Nat.Coprime.prod_left
  intro k g
  have k' := mem_range.mp g
  apply Nat.Coprime.prod_left
  intro s w
  by_cases l : k=j
  · subst k
    apply Nat.Coprime.prod_right
    intro t q
    by_cases r : weight m L x x s = 0
    · simp [Grid.power,r]
    by_cases r' : weight m L y y t = 0
    · simp [Grid.power,r']
    obtain ⟨d,z⟩ := card_pos.mp (Nat.pos_of_ne_zero r)
    obtain ⟨c,o⟩ := card_pos.mp (Nat.pos_of_ne_zero r')
    have m' := (mem_filter.mp z).2
    have m'' := (mem_filter.mp o).2
    have cb := mem_range.mp (mem_filter.mp (mem_filter.mp o).1).1
    have x' : i ∉ s := by rw [←m'];simp [level,a]
    have y' : i ∈ t := by rw [←m''];simp [level,u,b,cb]
    exact ((Nat.coprime_primes (h.prime j v s w) (h.prime j v t q)).mpr (e s w t q x' y')).pow _ _
  exact (Nat.Coprime.of_dvd_left (h.poles k k' s w) (h.foreign v (Ne.symm l) L y y)).pow_left _

#print axioms Twin.away
#print axioms twin_grid
#print axioms Twin.split

end
end ThreeCubesResearch.HA
