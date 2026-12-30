import Dec30QCSolidCRT
import Dec30QCSolidMods

/-! A single evaluation-lattice seed works at every prescribed prime. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

open NormGrid

def Avoid (m d : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℤ) ∣ m → ¬(p:ℤ) ∣ d

theorem Avoid.coprime {m d : ℤ} (h : Avoid m d) : IsCoprime m d := by
  apply Line.pair_cop
  intro p hp u v
  exact h p hp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp u)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp v)

variable {n x y z : ℤ}

theorem base (he : x^3+y^3+z^3=n) :
    (x:Eis)^3+(((y+z:ℤ):ℤ):Eis)*beta y z*star (beta y z)=n := by
  rw [_root_.mul_assoc,beta_norm,←Int.cast_pow,←Int.cast_mul,←Int.cast_add]
  congr 1
  linear_combination he

theorem start {m : ℤ} (h : Primitive x y z) (he : x^3+y^3+z^3=n)
    (hs : ¬3 ∣ y+z) (k : ℤ) (hm : m ≠ 0) (hm3 : 3 ∣ m) :
    ∃ (B : Vec Eis) (q : Eis), Shape B k ∧ beta y z ∣ ev (x:Eis) B ∧
      N (n:Eis) B=q*beta y z ∧ Avoid m q.norm := by
  have local_data (p : ℕ) : ∃ r s t : ℤ,
      (p=3 → r=0 ∧ s=0 ∧ t=1) ∧ (p.Prime → p ≠ 3 →
        ¬(p:ℤ) ∣ (Seed.coeff (beta y z) n x (y+z) k r s t).norm) := by
    by_cases a : p.Prime ∧ p ≠ 3
    · obtain ⟨r,s,hh⟩ := Seed.local_seed a.1 a.2 h n k
      exact ⟨r,s,0,fun e => (a.2 e).elim,fun _ _ => hh⟩
    · exact ⟨0,0,1,fun _ => ⟨rfl,rfl,rfl⟩,fun b c => (a ⟨b,c⟩).elim⟩
  choose r s t spec using local_data
  obtain ⟨R,_,_,hr⟩ := pick hm r
  obtain ⟨S,_,_,hS⟩ := pick hm s
  obtain ⟨T,_,_,ht⟩ := pick hm t
  have a := (spec 3).1 rfl
  have b : Shape (Seed.vector (beta y z) x k R S T) k := Seed.shape (norm_beta_one hs) x k
    (by rw [hr 3 (by decide) hm3,a.1,Int.cast_zero])
    (by rw [hS 3 (by decide) hm3,a.2.1,Int.cast_zero])
    (by rw [ht 3 (by decide) hm3,a.2.2,Int.cast_one])
  have e := Seed.norm (beta y z) n x (y+z) k R S T (base he)
  refine ⟨_,_,b,Seed.eval _ _ _ _ _ _,e,?_⟩
  intro p hp u
  by_cases h₃ : p=3
  · subst p
    exact nz3.mp (by rw [b.multiplier (norm_beta_one hs) e]; decide)
  · exact avoid_mod (Seed.stable _ _ _ _ _ (hr p hp u) (hS p hp u) (ht p hp u))
      ((spec p).2 hp h₃)

#print axioms start

end Flag.Solid

end ThreeCubesResearch.QC
