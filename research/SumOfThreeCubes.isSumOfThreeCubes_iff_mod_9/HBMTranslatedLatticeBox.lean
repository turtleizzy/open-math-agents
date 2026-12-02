import HBMTranslatedIntegerCube
import HBMTranslatedWedge

/-! Uniform counts of signed cube fibers modulo m, and the primitive
cross-product incidence bound before Type II (4.10). -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedLatticeBox
open Finset HBMTranslatedGridParseval HBMTranslatedPrimitiveTriples HBMTranslatedSmallCRT
open scoped Classical

theorem box {m S : ℕ} [NeZero m] (z : Vec) (U : Finset Vec)
    (bounded : ∀ v∈U,∀ i,z i≤v i ∧ v i<z i+S) (R : Finset (Grid m 3))
    (admissible : ∀ v∈U,residue m v∈R) :
    U.card≤(S/m+1)^3*R.card := by
  classical
  let off (v : Vec) (i : Fin 3) := (v i-z i).toNat
  let tile (v : U) (i : Fin 3) : Fin (S/m+1) :=
    ⟨off v.val i/m,Nat.lt_succ_of_le (Nat.div_le_div_right (by
      have bh := bounded v.val v.property i
      dsimp only [off];omega))⟩
  let f (v : U) : (Fin 3→Fin (S/m+1))×R := (tile v,⟨residue m v.val,admissible _ v.property⟩)
  have inj : Function.Injective f := by
    intro v w e
    apply Subtype.ext
    funext i
    have qu := congrArg Fin.val (congrFun (congrArg Prod.fst e) i)
    change off v.val i/m=off w.val i/m at qu
    have same := congrFun (congrArg Subtype.val (congrArg Prod.snd e)) i
    change (v.val i:ZMod m)=(w.val i:ZMod m) at same
    have vo : ((off v.val i:ℕ):ℤ)=v.val i-z i := Int.toNat_of_nonneg (by have h := bounded v.val v.property i;omega)
    have wo : ((off w.val i:ℕ):ℤ)=w.val i-z i := Int.toNat_of_nonneg (by have h := bounded w.val w.property i;omega)
    have ce : (off v.val i:ZMod m)=off w.val i := by
      have cv := congrArg (fun t : ℤ => (t:ZMod m)) vo
      have cw := congrArg (fun t : ℤ => (t:ZMod m)) wo
      simp only [Int.cast_natCast,Int.cast_sub] at cv cw
      exact cv.trans ((congrArg (fun t : ZMod m => t-(z i:ZMod m)) same).trans cw.symm)
    have rm := (ZMod.natCast_eq_natCast_iff ..).1 ce
    have zz := Nat.mod_add_div (off v.val i) m
    have qq := Nat.mod_add_div (off w.val i) m
    rw [qu,show (off v.val i)%m=(off w.val i)%m from rm] at zz
    omega
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective f inj

def minors (m : ℕ) (x y : Vec) : Prop := ∀ i j,(m:ℤ)∣x i*y j-x j*y i

theorem bezout (x : Vec) (h : content x=1) : ∃ b : Vec,∑ i,b i*x i=1 := by
  let g := (x 1).gcd (x 2)
  have a := Int.gcd_eq_gcd_ab (x 0) (g:ℤ)
  have c := Int.gcd_eq_gcd_ab (x 1) (x 2)
  have hv : Int.gcd (x 0) (g:ℤ)=1 := by simpa [Int.gcd_def,g,content] using h
  let b : Vec := ![Int.gcdA (x 0) g,(Int.gcdB (x 0) g)*Int.gcdA (x 1) (x 2),
    (Int.gcdB (x 0) g)*Int.gcdB (x 1) (x 2)]
  refine ⟨b,?_⟩
  change (g:ℤ)=_ at c
  rw [hv] at a
  simp only [b,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  change _ + _ + (Int.gcdB (x 0) g * Int.gcdB (x 1) (x 2))*x 2=1
  linear_combination -a + Int.gcdB (x 0) g * (-c)

theorem cross_fiber {m S : ℕ} [NeZero m] (z : Vec) (U : Finset Vec)
    (bounded : ∀ v∈U,∀ i,z i≤v i ∧ v i<z i+S) (x : Vec) (prim : content x=1) :
    (U.filter (minors m x)).card≤(S/m+1)^3*m := by
  classical
  obtain ⟨b,bz⟩ := bezout x prim
  let V := U.filter (minors m x)
  let R := univ.image (fun s : ZMod m => fun i : Fin 3 => s*(x i:ZMod m))
  have hr : R.card≤ m := card_image_le.trans_eq (by simp [ZMod.card])
  apply (box z V (fun v h => bounded v (mem_filter.1 h).1) R ?_).trans (Nat.mul_le_mul_left _ hr)
  intro v hv
  have ch : (∑ i,(b i:ZMod m)*(x i:ZMod m))=1 := by exact_mod_cast congrArg (fun n : ℤ => (n:ZMod m)) bz
  refine mem_image.2 ⟨∑ i,(b i:ZMod m)*(v i:ZMod m),mem_univ _,?_⟩
  funext j
  apply HBMTranslatedWedge.scalar_of_minors (R:=ZMod m) _ _ _ ch _ j
  intro i t
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).2 ((mem_filter.1 hv).2 i t)
  simpa only [Int.cast_mul,Int.cast_sub,sub_eq_zero] using h

#print axioms box
#print axioms cross_fiber
end ThreeCubesResearch.HBMTranslatedLatticeBox
