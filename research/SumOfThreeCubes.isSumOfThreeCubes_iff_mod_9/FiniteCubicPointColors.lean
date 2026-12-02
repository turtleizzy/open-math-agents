import Mathlib

/-! A prime-denominator point integral at another prime has at most
three times the square of the latter prime possible affine residues. -/
noncomputable section
namespace ThreeCubesResearch.FiniteCubicPointColors
open Finset Polynomial
open scoped Classical

def level {l : ℕ} [NeZero l] (m : ZMod l) :=
  (univ : Finset (Fin 3 → ZMod l)).filter fun v => v 0^3+v 1^3+v 2^3=m

theorem count {l : ℕ} [Fact l.Prime] (m : ZMod l) : (level m).card≤3*l^2 := by
  let first (v : Fin 3 → ZMod l) := (v 0,v 1)
  have row (a : ZMod l × ZMod l) : ((level m).filter fun v => first v=a).card≤3 := by
    let f : (ZMod l)[X] := X^3-C (m-a.1^3-a.2^3)
    have deg : f.natDegree=3 := by dsimp [f];compute_degree!
    have nz : f≠0 := fun e => by simp [e] at deg
    have maps (v) (hv : v∈(level m).filter fun v => first v=a) : v 2∈f.roots.toFinset := by
      obtain ⟨mem,eq⟩ := mem_filter.mp hv
      have cub := (mem_filter.mp mem).2
      have left : v 0=a.1 := congrArg Prod.fst eq
      have right : v 1=a.2 := congrArg Prod.snd eq
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots nz).mpr
      simp only [f,IsRoot,eval_sub,eval_pow,eval_X,eval_C]
      rw [left,right] at cub
      linear_combination cub
    apply le_trans (b:=f.roots.toFinset.card) _ ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq deg))
    apply card_le_card_of_injOn (fun v : Fin 3 → ZMod l => v 2)
    · intro v hv
      exact maps v hv
    intro v hv w hw eq
    have same := ((mem_filter.mp hv).2).trans ((mem_filter.mp hw).2).symm
    funext i
    fin_cases i
    · exact congrArg Prod.fst same
    · exact congrArg Prod.snd same
    · exact eq
  calc _ = ∑a : ZMod l × ZMod l,((level m).filter fun v => first v=a).card :=
             card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
       _ ≤ ∑_a : ZMod l × ZMod l,3 := sum_le_sum (fun a _ => row a)
       _ = _ := by simp [pow_two,Nat.mul_comm]

theorem color {l : ℕ} (lp : l.Prime) (m : ℤ) (A : Finset ℕ) (X : ℕ → Fin 3 → ℤ)
    (unit : ∀p∈A,(p:ZMod l)≠0)
    (cub : ∀p∈A,X p 0^3+X p 1^3+X p 2^3=m*(p:ℤ)^3) :
    ∃ f : ℕ → Fin (3*l^2),∀p∈A,∀r∈A,f p=f r →
      ∀i : Fin 3,(l:ℤ)∣(r:ℤ)*X p i-(p:ℤ)*X r i := by
  let : Fact l.Prime := ⟨lp⟩
  let v (p : ℕ) (i : Fin 3) : ZMod l := (X p i:ZMod l)/p
  let S := level (m:ZMod l)
  have mem (p) (hp : p∈A) : v p∈S := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have e := congrArg (Int.castRingHom (ZMod l)) (cub p hp)
    simp only [map_add,map_mul,map_pow,Int.coe_castRingHom,Int.cast_natCast] at e
    dsimp only [v]
    field_simp [unit p hp]
    simpa only [mul_comm (m:ZMod l)] using e
  have cap : Fintype.card S≤3*l^2 := (Fintype.card_coe S).trans_le (count _)
  let enc (s : S) : Fin (3*l^2) := ((Fintype.equivFin S) s).castLE cap
  have inject : Function.Injective enc := by
    intro s t eq
    apply (Fintype.equivFin S).injective
    exact Fin.ext (congrArg (fun a : Fin (3*l^2) => a.val) eq)
  have mp : 0<3*l^2 := by have h := lp.pos;positivity
  let f (p : ℕ) : Fin (3*l^2) := if hp : p∈A then enc ⟨v p,mem p hp⟩ else ⟨0,mp⟩
  refine ⟨f,?_⟩
  intro p hp r hr eq i
  simp only [f,dif_pos hp,dif_pos hr] at eq
  have ve := congrArg (fun s : S => s.val i) (inject eq)
  change (X p i:ZMod l)/p=(X r i:ZMod l)/r at ve
  have cross := (div_eq_div_iff (unit p hp) (unit r hr)).mp ve
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  push_cast
  linear_combination cross

#print axioms count
#print axioms color
end ThreeCubesResearch.FiniteCubicPointColors
