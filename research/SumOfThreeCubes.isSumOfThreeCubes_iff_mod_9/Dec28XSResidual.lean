import Dec28XSArithmetic

/-! Finite residual trees on a sparse set of exponents. The number of
nodes only depends on the shell bound and the depth. -/
namespace ThreeCubesResearch.XS.Clusters

open Finset

def Shell (S : Finset ℕ) (B : ℕ) : Prop :=
  ∀ a : ℕ, 0<a → (S.filter fun y => a≤y ∧ y≤2*a).card≤B

def children (S : Finset ℕ) (d : ℕ) (x : ℤ) : Finset ℕ :=
  S.filter (fun y => 0<x ∧ x.toNat≤2*d*y ∧ y≤2*x.toNat)

def tree (S : Finset ℕ) (d : ℕ) : ℕ → ℤ → Finset ℤ
  | 0,x => {x}
  | k+1,x => insert x ((children S d x).biUnion (fun y => tree S d k (x-y)))

variable {S : Finset ℕ} {B d : ℕ}

theorem Shell.cover (h : Shell S B) (a : ℕ) (u : 0<a) (m : ℕ) (p : 0 < m) :
    (S.filter fun y => a≤y ∧ y≤(m+1)*a).card≤ m*B := by
  induction m,p using Nat.le_induction with
  | base => simpa using h a u
  | succ i hi ih =>
    let s := S.filter fun y => a≤y ∧ y≤(i+1)*a
    let t := S.filter fun y => (i+1)*a≤y ∧ y≤2*((i+1)*a)
    have sub : (S.filter fun y => a≤y ∧ y≤(i+1+1)*a)⊆s∪t := by
      intro y hy
      obtain ⟨g,b,c⟩ := mem_filter.mp hy
      rcases le_total y ((i+1)*a) with e|e
      · exact mem_union_left _ (mem_filter.mpr ⟨g,b,e⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨g,e,by nlinarith⟩)
    rw [Nat.succ_mul i B]
    exact (card_le_card sub).trans ((card_union_le s t).trans
      (add_le_add ih (h _ (by positivity))))

theorem Shell.children_bound (h : Shell S B) (hd : 0<d) (x : ℤ) :
    (children S d x).card≤8*d*B := by
  let a := max 1 (x.toNat/(2*d))
  have u : 0<a := by dsimp [a]; omega
  apply le_trans _ (h.cover a u (8*d) (by positivity))
  apply card_le_card
  intro y hy
  obtain ⟨g,p,q,s⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨g,?_,?_⟩
  · apply max_le
    · by_contra! e
      rw [show y=0 by omega,mul_zero] at q
      omega
    · exact Nat.div_le_of_le_mul q
  · have f : x.toNat/(2*d)≤a := le_max_right _ _
    have t := Nat.lt_div_mul_add (a:=x.toNat) (show 0<2*d by positivity)
    nlinarith [Nat.mul_le_mul_right (2*d) f]

theorem Shell.tree_bound (h : Shell S B) (hd : 0<d) (k : ℕ) (x : ℤ) :
    (tree S d k x).card≤(8*d*B+1)^k := by
  induction k generalizing x with
  | zero => simp [tree]
  | succ k ih =>
    rw [tree,pow_succ']
    apply (card_insert_le _ _).trans
    have q := card_biUnion_le_card_mul (children S d x) (fun y => tree S d k (x-y))
      ((8*d*B+1)^k) (fun y _ => ih _)
    have a := q.trans (Nat.mul_le_mul_right _ (h.children_bound hd x))
    have b := one_le_pow₀ (show 1≤8*d*B+1 by omega) (n:=k)
    rw [add_mul,one_mul]
    exact add_le_add a b

#print axioms Shell.children_bound
#print axioms Shell.tree_bound
end ThreeCubesResearch.XS.Clusters
