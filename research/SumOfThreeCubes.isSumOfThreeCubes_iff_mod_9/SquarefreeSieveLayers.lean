import SquarefreeSieveExponent
import SquarefreeMertensBlocks

/-! The explicit disjoint prime blocks along a tower of repeated squaring. -/
namespace ThreeCubesResearch.SquarefreeBonferroni
open Finset SquarefreeMertensBlocks

noncomputable def pool (n : ℕ) := (Ioc 0 n).filter Nat.Prime
def tower (B k : ℕ) := B^(2^k)
noncomputable def layer (B k : ℕ) := pool (tower B (k+1)) \ pool (tower B k)
def reverseLevel (N : ℕ) (j : BlockIndex) := 3*N-blockNumber j-1
noncomputable def groupedLayer (B N : ℕ) (j : BlockIndex) := layer B (reverseLevel N j)

@[simp] theorem mem_pool (p n : ℕ) : p∈pool n ↔ p.Prime ∧ p≤n := by
  simp only [pool,mem_filter,mem_Ioc];constructor
  · rintro ⟨⟨_,h⟩,hp⟩;exact ⟨hp,h⟩
  · rintro ⟨hp,h⟩;exact ⟨⟨hp.pos,h⟩,hp⟩

theorem pool_primesTo (n : ℕ) : pool n=primesTo (n:ℝ) := by simp [pool,primesTo]

theorem tower_succ (B k : ℕ) : tower B (k+1)=tower B k^2 := by simp [tower,pow_succ, pow_mul]

theorem tower_mono {B : ℕ} (h : 0<B) : Monotone (tower B) :=
  fun _ _ hkl => Nat.pow_le_pow_right h (Nat.pow_le_pow_right (by decide : 0<2) hkl)

theorem mem_layer (p B k : ℕ) : p∈layer B k ↔ p.Prime ∧ tower B k<p ∧ p≤tower B (k+1) := by
  simp only [layer,mem_sdiff,mem_pool];grind

private theorem all_layers (B m : ℕ) (hb:0<B) : pool B ∪ (range m).biUnion (layer B)=pool (tower B m) := by
  induction m with
  | zero => simp [tower]
  | succ m ih =>
    rw [range_add_one,biUnion_insert,show pool B ∪ (layer B m ∪ (range m).biUnion (layer B)) = (pool B ∪ (range m).biUnion (layer B)) ∪ layer B m by ac_rfl,ih]
    ext p;simp only [mem_union,mem_pool,mem_layer]
    have h := tower_mono hb (Nat.le_succ m)
    grind

private theorem reverse_inj {N : ℕ} {i j : BlockIndex} (hi:i∈blockSet N) (hj:j∈blockSet N)
    (eq : reverseLevel N i=reverseLevel N j) : i=j := by
  have h1 := blockNumber_lt hi;have h2 := blockNumber_lt hj
  dsimp [reverseLevel] at eq
  have ee : blockNumber i=blockNumber j := by omega
  have := i.2.isLt;have := j.2.isLt
  dsimp [blockNumber] at ee
  apply Prod.ext (by omega);apply Fin.ext;omega

theorem cover_layers (B N : ℕ) (hb : 0<B) :
    pool B ∪ (blockSet N).biUnion (groupedLayer B N)=pool (tower B (3*N)) := by
  rw [←all_layers B _ hb];congr 1;ext p
  simp only [mem_biUnion]
  constructor
  · rintro ⟨j,hj,hp⟩
    have h := blockNumber_lt hj
    exact ⟨reverseLevel N j,mem_range.mpr (by dsimp [reverseLevel];omega),hp⟩
  · rintro ⟨k,hk,hp⟩;have h := mem_range.mp hk
    let m := 3*N-k-1
    let j : BlockIndex := (m/3,⟨m%3,Nat.mod_lt _ (by decide)⟩)
    have hj : j∈blockSet N := mem_product.mpr ⟨mem_range.mpr (by dsimp [j,m];omega),mem_univ _⟩
    have rk : reverseLevel N j=k := by dsimp [reverseLevel,blockNumber,j,m];omega
    exact ⟨j,hj,by simpa only [groupedLayer,rk] using hp⟩

theorem layers_disjoint (B N : ℕ) (hb:0<B) :
    ∀i∈blockSet N,∀j∈blockSet N,i≠j → Disjoint (groupedLayer B N i) (groupedLayer B N j) := by
  intro i hi j hj ne;rw [Finset.disjoint_left];intro p hp hq
  obtain ⟨_,lo,up⟩ := (mem_layer _ _ _).mp hp
  obtain ⟨_,low,high⟩ := (mem_layer _ _ _).mp hq
  have diff : reverseLevel N i≠reverseLevel N j := fun eq => ne (reverse_inj hi hj eq)
  rcases lt_or_gt_of_ne diff with lt|gt
  · exact (Nat.not_lt_of_ge (up.trans (tower_mono hb lt))) low
  · exact (Nat.not_lt_of_ge (high.trans (tower_mono hb gt))) lo

theorem small_disjoint (B N : ℕ) (hb:0<B) : Disjoint (pool B) ((blockSet N).biUnion (groupedLayer B N)) := by
  rw [Finset.disjoint_left];intro p hp hq
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hq
  have ge := tower_mono hb (Nat.zero_le (reverseLevel N j))
  simp only [tower,pow_zero,pow_one] at ge
  exact (Nat.not_lt_of_ge ((mem_pool ..).mp hp).2) (lt_of_le_of_lt ge ((mem_layer _ _ _).mp h).2.1)

theorem layer_cap {B N : ℕ} {j : BlockIndex} (hj:j∈blockSet N) {p : ℕ} (hp:p∈groupedLayer B N j) :
    p≤B^(2^(3*N-blockNumber j)) := by
  have h := blockNumber_lt hj
  have e : reverseLevel N j+1=3*N-blockNumber j := by dsimp [reverseLevel];omega
  simpa only [e,tower] using ((mem_layer _ _ _).mp hp).2.2

#print axioms cover_layers
#print axioms layers_disjoint
end ThreeCubesResearch.SquarefreeBonferroni
