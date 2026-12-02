import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Lattice-point count in a projected plane using one shortest lattice
vector. Two independent points must be present. Their determinant and all
other lattice determinants are multiples of R. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedPlaneLattice
open Finset
open scoped Classical
abbrev P2 := ℤ×ℤ

def det (s x : P2) := s.1*x.2-s.2*x.1
def ht (x : P2) := max x.1.natAbs x.2.natAbs

theorem ht_positive {x : P2} (nz : x≠0) : 0<ht x := by
  by_contra! zero;apply nz;apply Prod.ext <;> dsimp [ht] at zero ⊢ <;> omega

theorem det_bound (x y : P2) : (det x y).natAbs≤2*ht x*ht y := by
  have a := Int.natAbs_add_le (x.1*y.2) (-(x.2*y.1))
  rw [←sub_eq_add_neg,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul] at a
  have first := Nat.mul_le_mul (le_max_left x.1.natAbs x.2.natAbs) (le_max_right y.1.natAbs y.2.natAbs)
  have second := Nat.mul_le_mul (le_max_right x.1.natAbs x.2.natAbs) (le_max_left y.1.natAbs y.2.natAbs)
  dsimp [ht,det];nlinarith only [a,first,second]

def axis (s x : P2) := if s.2.natAbs≤s.1.natAbs then x.1 else x.2

theorem collinear {s u : P2} (sp : 0<ht s) (zero : det s u=0) : ht u=(axis s u).natAbs := by
  have eq := congrArg Int.natAbs (show s.1*u.2=s.2*u.1 from sub_eq_zero.1 zero)
  simp only [Int.natAbs_mul] at eq
  dsimp only [ht] at sp
  dsimp only [ht,axis]
  split_ifs with h
  · rw [max_eq_left h] at sp
    apply max_eq_left
    exact Nat.le_of_mul_le_mul_left (eq.le.trans (Nat.mul_le_mul_right _ h)) sp
  · have h' := (lt_of_not_ge h).le
    rw [max_eq_right h'] at sp
    apply max_eq_right
    exact Nat.le_of_mul_le_mul_left (eq.symm.le.trans (Nat.mul_le_mul_right _ h')) sp

private theorem bin_gap {d : ℕ} (dp : 0<d) {x y : ℤ} (hx : 0≤x) (hy : 0≤y)
    (same : x.toNat/d=y.toNat/d) : (x-y).natAbs<d := by
  have a := Nat.div_add_mod x.toNat d
  have b := Nat.div_add_mod y.toNat d
  rw [same] at a
  have u := Nat.mod_lt x.toNat dp
  have v := Nat.mod_lt y.toNat dp
  omega

/-- A rank-two lattice with covolume divisible by R contributes at most
18 W²/R points in a square of radius W as soon as two independent points
of the lattice occur there. The constant is independent of the lattice. -/
theorem count (L : AddSubgroup P2) (U : Finset P2) (R W : ℕ) (rp : 0<R)
    (modulus : ∀ s∈L,∀ x∈L,(R:ℤ)∣det s x) (lattice : ∀ x∈U,x∈L)
    (height : ∀ x∈U,ht x≤W) (indep : ∃ u∈U,∃ v∈U,det u v≠0) :
    (U.card:ℝ)≤18*(W:ℝ)^2/R := by
  classical
  obtain ⟨u,hu,v,hv,ind⟩ := indep
  have un : u≠0 := by rintro rfl;exact ind (by simp [det])
  let pred (l : ℕ) := 0<l ∧ ∃ s : P2,s∈L ∧ ht s=l
  have ex : ∃ l,pred l := ⟨ht u,ht_positive un,u,lattice u hu,rfl⟩
  let l := Nat.find ex
  obtain ⟨lp,s,ls,sh⟩ := Nat.find_spec ex
  have min (x : P2) (hx : x∈L) (nz : x≠0) : l≤ht x := Nat.find_min' ex ⟨ht_positive nz,x,hx,rfl⟩
  have sl : ht s=l := sh
  have lpos : 0<l := lp
  have lw : l≤W := (min u (lattice _ hu) un).trans (height _ hu)
  have not_both : det s u≠0 ∨ det s v≠0 := by
    by_contra! neg
    have so : s.1≠0 ∨ s.2≠0 := by by_contra! z;dsimp [ht] at sl;rw [z.1,z.2] at sl;simp at sl;omega
    have A := neg.1;have B := neg.2;dsimp [det] at A B ind
    rcases so with sn|sn
    · exact ind (mul_left_cancel₀ sn (by linear_combination u.1 * B-v.1 * A : s.1*(u.1*v.2-u.2*v.1)=s.1*0))
    · exact ind (mul_left_cancel₀ sn (by linear_combination u.2 * B-v.2 * A : s.2*(u.1*v.2-u.2*v.1)=s.2*0))
  have lim (x : P2) (hx : x∈U) : (det s x).natAbs≤2*l*W :=
    (det_bound s x).trans (Nat.mul_le_mul (by rw [sl]) (height x hx))
  have positive (x) (hx : x∈U) (z : det s x≠0) : R≤2*l*W := by
    have m := Nat.le_of_dvd (Int.natAbs_pos.2 z) (Int.natAbs_dvd_natAbs.2 (modulus s ls x (lattice x hx)))
    simpa only [Int.natAbs_natCast] using m.trans (lim x hx)
  have area : R≤2*l*W := not_both.elim (positive u hu) (positive v hv)
  let D := 2*l*W/R
  have Rz : (R:ℤ)≠0 := by exact_mod_cast rp.ne'
  have qabs (x) (hx : x∈U) : (det s x/R).natAbs≤D := by
    have eq := Int.ediv_mul_cancel (modulus s ls x (lattice x hx))
    have ar := congrArg Int.natAbs eq
    rw [Int.natAbs_mul,Int.natAbs_natCast] at ar
    exact (Nat.le_div_iff_mul_le rp).2 (ar.le.trans (lim x hx))
  have axis_lim (x) (hx : x∈U) : (axis s x).natAbs≤W := by
    dsimp [axis];split_ifs
    · exact (le_max_left ..).trans (height x hx)
    · exact (le_max_right ..).trans (height x hx)
  let tag₁ (x : U) : Fin (2*D+1) := ⟨(det s x.val/R+D).toNat,by have := qabs x.val x.property;omega⟩
  let tag₂ (x : U) : Fin (2*W/l+1) := ⟨(axis s x.val+W).toNat/l,by
    have := axis_lim x.val x.property
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩
  let tag (x : U) := (tag₁ x,tag₂ x)
  have inj : Function.Injective tag := by
    intro x y same
    have d := congrArg Fin.val (congrArg Prod.fst same)
    change (det s x.val/R+D).toNat=(det s y.val/R+D).toNat at d
    have dx := qabs x.val x.property
    have dy := qabs y.val y.property
    have dq : det s x.val/R=det s y.val/R := by omega
    have eq : det s x.val=det s y.val := by
      rw [←Int.ediv_mul_cancel (modulus s ls _ (lattice _ x.property)),←Int.ediv_mul_cancel (modulus s ls _ (lattice _ y.property)),dq]
    let w := x.val-y.val
    have inL : w∈L := L.sub_mem (lattice _ x.property) (lattice _ y.property)
    have mod : det s w=0 := by
      change s.1*(x.val.2-y.val.2)-s.2*(x.val.1-y.val.1)=0
      dsimp [det] at eq;linear_combination eq
    have ax : axis s w=axis s x.val-axis s y.val := by dsimp [w,axis];split_ifs <;> rfl
    have hgap := congrArg Fin.val (congrArg Prod.snd same)
    have xp := axis_lim x.val x.property;have yp := axis_lim y.val y.property
    have gap := bin_gap lpos (x:=axis s x.val+W) (y:=axis s y.val+W) (by omega) (by omega) hgap
    rw [add_sub_add_right_eq_sub,←ax,←collinear (sl ▸ lpos) mod] at gap
    by_contra ne
    exact (not_lt_of_ge (min w inL (sub_ne_zero.2 (fun e => ne (Subtype.ext e))))) gap
  have count := Fintype.card_le_of_injective tag inj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at count
  have lr : 0<(l:ℝ) := by exact_mod_cast lpos
  have rr : 0<(R:ℝ) := by exact_mod_cast rp
  have wr : 0<(W:ℝ) := by exact_mod_cast lpos.trans_le lw
  have h1 : ((2*D+1:ℕ):ℝ)≤6*l*W/R := by
    have dd : (D:ℝ)*R≤2*l*W := by exact_mod_cast Nat.div_mul_le_self (2*l*W) R
    have ar : (R:ℝ)≤2*l*W := by exact_mod_cast area
    apply (le_div_iff₀ rr).2
    push_cast;nlinarith
  have h2 : ((2*W/l+1:ℕ):ℝ)≤3*W/l := by
    have dw : ((2*W/l:ℕ):ℝ)*l≤2*W := by exact_mod_cast Nat.div_mul_le_self (2*W) l
    have ll : (l:ℝ)≤W := by exact_mod_cast lw
    apply (le_div_iff₀ lr).2
    push_cast;nlinarith
  calc
    _ ≤ ((2*D+1:ℕ):ℝ)*((2*W/l+1:ℕ):ℝ) := by exact_mod_cast count
    _ ≤ (6*l*W/R)*(3*W/l) := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
    _ = _ := by field_simp;ring

#print axioms count
end ThreeCubesResearch.HBMTranslatedPlaneLattice
