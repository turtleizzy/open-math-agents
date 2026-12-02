module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace ThreeCubesResearch.SplitPrimeCubicCosets

private theorem blocks {G : Type*} [CommGroup G] (g : G) (f : G → ℂ)
    (invar : ∀ x v, f (x*v^3)=f x) (k : ℕ) :
    ∑ i ∈ Finset.range (3*k), f (g^i) = (k:ℂ)*(f 1+f g+f (g^2)) := by
  have block (t j : ℕ) : f (g^(3*t+j))=f (g^j) := by
    have e : g^(3*t+j)=g^j*(g^t)^3 := by rw [←pow_mul,←pow_add];congr 1;omega
    rw [e,invar]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3*(k+1)=3*k+2+1 by omega, Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    rw [block k 2,block k 1,show f (g^(3*k))=f 1 by simpa using block k 0]
    simp only [pow_one,Nat.cast_succ]
    ring

/-- One generator supplies all three cosets and their common multiplicity
for every cube-invariant complex-valued function. -/
public theorem three_cosets {p : ℕ} [Fact p.Prime] (hs : p%3=1) :
    ∃ g : (ZMod p)ˣ,
      (∀ u : (ZMod p)ˣ, ∃ i : Fin 3, ∃ v : (ZMod p)ˣ, u=g^i.val*v^3) ∧
      (∀ f : (ZMod p)ˣ → ℂ, (∀ x v, f (x*v^3)=f x) →
        (∑ u : (ZMod p)ˣ, f u)=(((p-1)/3 : ℕ):ℂ)*(f 1+f g+f (g^2))) := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have cov := IsCyclic.image_range_orderOf hg
  have order : orderOf g=p-1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card]
  refine ⟨g,?_,?_⟩
  · intro u
    have mem : u ∈ (Finset.range (orderOf g)).image (fun i => g^i) := by rw [cov];simp
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp mem
    refine ⟨⟨k%3,Nat.mod_lt _ (by decide)⟩,g^(k/3),?_⟩
    rw [←hk,←pow_mul,←pow_add]
    congr 1
    change k = k%3 + k/3*3
    omega
  · intro f hf
    calc
      (∑ u : (ZMod p)ˣ, f u) = ∑ i ∈ Finset.range (orderOf g), f (g^i) := by
        rw [←cov]
        apply Finset.sum_image
        intro i hi j hj eq
        exact pow_injOn_Iio_orderOf (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) eq
      _ = _ := by
        have size : orderOf g=3*((p-1)/3) := by omega
        rw [size];exact blocks g f hf _

/-- Exactly three units have cube one. -/
public theorem three_roots {p : ℕ} [Fact p.Prime] (hs : p%3=1) :
    Nat.card {u : (ZMod p)ˣ // u^3=1} = 3 := by
  change Nat.card (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).ker=3
  rw [IsCyclic.card_powMonoidHom_ker,Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card]
  exact Nat.gcd_eq_right (by omega)

#print axioms three_cosets
#print axioms three_roots
end ThreeCubesResearch.SplitPrimeCubicCosets
