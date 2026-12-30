import Dec30SieveScale

/-! Construction of a large family of reduced residue classes avoiding one at auxiliary primes. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

variable {S T U : Finset ℕ}

variable {L M : ℕ}

def family (L : ℕ) (S : Finset ℕ) (A : Finset (ZMod M)) : Prop :=
  (∀ a ∈ A, IsUnit a) ∧ ∀ x : ℕ, (x:ZMod M) ∈ A →
    (x:ZMod L)=1 ∧ ∀ p ∈ S, (x:ZMod p)≠1

def both (cop : m.Coprime n) (A : Finset (ZMod m)) (B : Finset (ZMod n)) :
    Finset (ZMod (m*n)) :=
  (A ×ˢ B).map (ZMod.chineseRemainder cop).symm.toEquiv.toEmbedding

theorem both_density (cop : m.Coprime n) (A : Finset (ZMod m)) (B : Finset (ZMod n)) :
    density (both cop A B) = density A * density B := by
  rw [density,both,card_map,card_product,Nat.totient_mul cop,Nat.cast_mul,Nat.cast_mul,
    density,density,div_mul_div_comm]

theorem both_units (cop : m.Coprime n) {A : Finset (ZMod m)} {B : Finset (ZMod n)}
    (a : ∀ z ∈ A, IsUnit z) (b : ∀ z ∈ B, IsUnit z) :
    ∀ z ∈ both cop A B, IsUnit z := by
  intro z h
  obtain ⟨⟨x,y⟩,e,rfl⟩ := mem_map.mp h
  obtain ⟨i,j⟩ := mem_product.mp e
  exact IsUnit.map (ZMod.chineseRemainder cop).symm
    (show IsUnit (x,y) from Prod.isUnit_iff.mpr ⟨a _ i,b _ j⟩)

theorem both_mem (cop : m.Coprime n) {A : Finset (ZMod m)} {B : Finset (ZMod n)}
    {x : ℕ} (h : (x:ZMod (m*n)) ∈ both cop A B) :
    (x:ZMod m) ∈ A ∧ (x:ZMod n) ∈ B := by
  obtain ⟨z,i,e⟩ := mem_map.mp h
  change (ZMod.chineseRemainder cop).symm z=(x:ZMod (m*n)) at e
  rw [RingEquiv.symm_apply_eq,map_natCast] at e
  subst z
  exact mem_product.mp i

def pool (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  (Finset.univ.erase 0).erase 1

def loss (p : ℕ) := ((p:ℝ)-2)/(p-1)

theorem pool_density (p : ℕ) [hp : Fact p.Prime] : density (pool p) = loss p := by
  rw [density,pool,card_erase_of_mem (by simp),card_erase_of_mem (by simp),card_univ,
    ZMod.card,Nat.totient_prime hp.out,Nat.cast_sub (by have := hp.out.two_le;omega),
    Nat.cast_sub hp.out.one_le,Nat.cast_one]
  unfold loss
  ring

#print axioms both_units
#print axioms both_mem
#print axioms pool_density

end

end ThreeCubesResearch.Sieve
