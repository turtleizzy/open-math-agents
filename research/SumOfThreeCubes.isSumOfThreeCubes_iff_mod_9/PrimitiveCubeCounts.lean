import CancellationCounts
import Mathlib.Data.Fin.Tuple.Basic

/-! Exact counts on a primitive ternary residue row. -/
namespace ThreeCubesResearch.PrimitiveCubeCounts
open CancellationCounts

theorem fiber (q : ℕ) [NeZero q] (F : Fin 3 → ZMod q → ZMod q)
    (i : Fin 3) (bij : Function.Bijective (F i)) (c : ZMod q) :
    (∑ x : V q, if (∑ j,F j ((x j).val:ZMod q))=c then 1 else 0 : ℕ)=q^2 := by
  classical
  let E : Fin q × (Fin 2 → Fin q) ≃ V q := Fin.insertNthEquiv (fun _ => Fin q) i
  let G (x : V q) := ∑ j,F j ((x j).val:ZMod q)
  let K (v : Fin 2 → Fin q) := ∑ j,F (i.succAbove j) ((v j).val:ZMod q)
  have split (a : Fin q) (v : Fin 2 → Fin q) :
      G (E (a,v))=F i (a.val:ZMod q)+K v := by
    dsimp only [G,E,Fin.insertNthEquiv,K]
    rw [Fin.sum_univ_succAbove _ i]
    simp
  have one (v : Fin 2 → Fin q) : (∑ a : Fin q, if G (E (a,v))=c then 1 else 0 : ℕ)=1 := by
    let T := ((ZMod.finEquiv q).toEquiv.trans (Equiv.ofBijective (F i) bij)).trans (Equiv.addRight (K v))
    have cast (a : Fin q) : ZMod.finEquiv q a=(a.val:ZMod q) := by
      cases q with
      | zero => exact False.elim (NeZero.ne 0 rfl)
      | succ q => exact (Fin.natCast_eq_mk a.isLt).symm
    have ev (a : Fin q) : T a=G (E (a,v)) := by
      change F i (ZMod.finEquiv q a)+K v=_
      rw [cast,split]
    simp_rw [←ev]
    have s := T.sum_comp (fun v : ZMod q => if v=c then (1:ℕ) else 0)
    simpa using s
  change (∑ x : V q, if G x=c then 1 else 0 : ℕ)=_
  rw [←E.sum_comp (fun x => if G x=c then (1:ℕ) else 0),Fintype.sum_prod_type_right]
  simp_rw [one]
  simp [Fintype.card_pi]

def level (d : V 3) (x : Fin 3 → ℤ) : ℤ :=
  ∑ i, shift ((d i).val:ℤ) (x i)

theorem primitive (k : ℕ) (d : V 3) (unit : goodDigit d) (a : ℤ) :
    (∑ x : V (3^k), if level d (fun i => (x i).val) ≡ a [ZMOD ((3^k:ℕ):ℤ)]
      then 1 else 0 : ℕ)=(3^k)^2 := by
  obtain ⟨i,hi⟩ := unit
  have hni : ¬3∣(d i).val := by
    have := (d i).isLt
    have nz : (d i).val≠0 := fun h => hi (Fin.ext h)
    omega
  have eq (x : V (3^k)) : level d (fun i => (x i).val) ≡ a [ZMOD ((3^k:ℕ):ℤ)] ↔
      (∑ j,shift ((d j).val:ZMod (3^k)) ((x j).val:ZMod (3^k)))=(a:ZMod (3^k)) := by
    rw [←ZMod.intCast_eq_intCast_iff]
    simp [level,shift]
  simp_rw [eq]
  exact fiber _ (fun j => shift ((d j).val:ZMod (3^k))) i (shift_perm k hni) _

#print axioms fiber
#print axioms primitive
end ThreeCubesResearch.PrimitiveCubeCounts
