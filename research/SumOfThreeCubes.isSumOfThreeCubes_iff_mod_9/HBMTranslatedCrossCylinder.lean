import HBMTranslatedCrossMoment

/-! Direct congruence counting in a thin cylinder about a primitive vector.
This handles every small determinant in the initial Type II reduction at
once, without splitting the range according to the physical cube size. -/
namespace ThreeCubesResearch.HBMTranslatedCrossCylinder
open Finset HBMTranslatedPrimitiveTriples HBMTranslatedLatticeBox
open scoped Classical

def minor (x y : Vec) (j i : Fin 3) := x j*y i-x i*y j

def cell (m : ℕ) (a x : ℤ) := (x-a).toNat/m

theorem cell_inj {m : ℕ} {a x y : ℤ} (lx : a≤x) (ly : a≤y)
    (mod : (m:ℤ)∣x-y) (q : cell m a x=cell m a y) : x=y := by
  have ax := Int.toNat_of_nonneg (show 0≤x-a by omega)
  have ay := Int.toNat_of_nonneg (show 0≤y-a by omega)
  have same : ((x-a).toNat:ZMod m)=(y-a).toNat := by
    have conv (v : ℤ) (ev : (v.toNat:ℤ)=v) : (v.toNat:ZMod m)=v := by
      have h := congrArg (fun k : ℤ => (k:ZMod m)) ev
      simpa only [Int.cast_natCast] using h
    rw [conv _ ax,conv _ ay,Int.cast_sub,Int.cast_sub]
    have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).2 mod
    rw [Int.cast_sub,sub_eq_zero] at dvd
    rw [dvd]
  have rem := (ZMod.natCast_eq_natCast_iff ..).1 same
  have xeq := Nat.mod_add_div (x-a).toNat m
  have yeq := Nat.mod_add_div (y-a).toNat m
  change (x-a).toNat/m=(y-a).toNat/m at q
  rw [q,show (x-a).toNat%m=(y-a).toNat%m from rem] at xeq
  omega

theorem cylinder {m : ℕ} [NeZero m] (x : Vec) (j : Fin 3) (non : x j≠0)
    (prim : content x=1) (H R : ℕ) (U : Finset Vec)
    (wedge : ∀ y∈U,minors m x y)
    (axis : ∀ y∈U,(y j).natAbs≤H)
    (narrow : ∀ y∈U,∀ i,(minor x y j i).natAbs≤ m*(x j).natAbs*R) :
    U.card≤(2*H+m)*(2*R+1)^2 := by
  classical
  obtain ⟨b,bz⟩ := bezout x prim
  let scalarTag (y : Vec) := ∑ i,(b i:ZMod m)*(y i:ZMod m)
  have eq (y) (h : y∈U) (i) : scalarTag y*(x i:ZMod m)=y i := by
    apply HBMTranslatedWedge.scalar_of_minors (R:=ZMod m) _ _ _ _ _ i
    · exact_mod_cast congrArg (fun n : ℤ => (n:ZMod m)) bz
    · intro l k
      simpa only [Int.cast_mul,Int.cast_sub,sub_eq_zero] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).2 (wedge y h l k)
  let M := m*(x j).natAbs
  have Mp : 0<M := Nat.mul_pos (NeZero.pos _) (Int.natAbs_pos.2 non)
  have lim (u : ℤ) (n : ℕ) (h : u.natAbs≤n) : -(n:ℤ)≤u ∧ u≤n := by
    have a : |u|≤(n:ℤ) := by simpa only [Int.natCast_natAbs] using (Int.ofNat_le.2 h)
    exact abs_le.1 a
  let axisTag (v : U) : Fin (2*H/m+1) := ⟨cell m (-(H:ℤ)) (v.val j),Nat.lt_succ_of_le
    (Nat.div_le_div_right (by have hl := lim _ H (axis v.val v.property);omega))⟩
  let Side := {i : Fin 3 // i≠j}
  let sideTag (v : U) (i : Side) : Fin (2*R+1) :=
    ⟨cell M (-(M*R:ℕ)) (minor x v.val j i.val),by
      apply (Nat.div_lt_iff_lt_mul Mp).2
      have hl := lim _ (M*R) (narrow v.val v.property i.val)
      rw [Nat.cast_mul] at hl
      have cap : (minor x v.val j i.val-(-(M*R:ℕ):ℤ)).toNat≤2*(M*R) := by push_cast;omega
      exact cap.trans_lt (by nlinarith only [Mp])⟩
  let f (v : U) := (scalarTag v.val,axisTag v,sideTag v)
  have inj : Function.Injective f := by
    intro v w equal
    have same := congrArg Prod.fst equal
    change scalarTag v.val=scalarTag w.val at same
    have dvd (i) : (m:ℤ)∣v.val i-w.val i := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1
      rw [Int.cast_sub,←eq _ v.property i,←eq _ w.property i,same,sub_self]
    have ej : v.val j=w.val j := cell_inj (lim _ H (axis v.val v.property)).1
      (lim _ H (axis w.val w.property)).1 (dvd j) (congrArg Fin.val (congrArg (fun z => z.2.1) equal))
    apply Subtype.ext;funext i
    by_cases eij : i=j
    · simpa only [eij] using ej
    let t : Side := ⟨i,eij⟩
    have dm : (M:ℤ)∣minor x v.val j i-minor x w.val j i := by
      have move : minor x v.val j i-minor x w.val j i=x j*(v.val i-w.val i) := by
        dsimp only [minor];rw [ej];ring
      rw [move,←Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_mul]
      dsimp only [M]
      rw [Nat.mul_comm m]
      exact Nat.mul_dvd_mul_left _ (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.2 (dvd i))
    have dmin := cell_inj (lim _ (M*R) (narrow v.val v.property i)).1
      (lim _ (M*R) (narrow w.val w.property i)).1 dm
      (congrArg Fin.val (congrFun (congrArg (fun z => z.2.2) equal) t))
    dsimp only [minor] at dmin
    rw [ej,sub_left_inj] at dmin
    exact mul_left_cancel₀ non dmin
  have cardSide : Fintype.card Side=2 := by
    change Fintype.card {i : Fin 3 // ¬i=j}=2
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq];decide
  have card := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,cardSide] at card
  apply card.trans
  rw [←Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  have n := Nat.div_mul_le_self (2*H) m
  nlinarith

/-- On the source scales W~V^(1/3), every determinant contributes at
most a constant times X²/V candidates for the second row, independently
of the first row and of the determinant. -/
theorem field_scale {m : ℕ} [NeZero m] (x : Vec) (j : Fin 3) (prim : content x=1)
    {C W X : ℝ} (c1 : 1≤C) (w1 : 1≤W) (wx : W^2≤X)
    (xm : W≤(x j).natAbs) (mw : (m:ℝ)≤C*W) (U : Finset Vec)
    (wedge : ∀ y∈U,minors m x y) (axis : ∀ y∈U,((y j).natAbs:ℝ)≤C*W)
    (narrow : ∀ y∈U,∀ i,((minor x y j i).natAbs:ℝ)≤C*m*X/W) :
    (U.card:ℝ)≤125*C^3*X^2/W^3 := by
  let H := ⌈C*W⌉₊
  let r := C*X/W^2
  let R := ⌈r⌉₊
  have wp := zero_lt_one.trans_le w1
  have cp := zero_lt_one.trans_le c1
  have xp := (sq_pos_of_pos wp).trans_le wx
  have CW := one_le_mul_of_one_le_of_one_le c1 w1
  have rp : 1≤r := by
    dsimp only [r];apply (one_le_div (sq_pos_of_pos wp)).2
    exact wx.trans (le_mul_of_one_le_left xp.le c1)
  have axis' (y) (hy : y∈U) : (y j).natAbs≤H := by exact_mod_cast ((axis y hy).trans (Nat.le_ceil _))
  have nar (y) (hy : y∈U) (i) : (minor x y j i).natAbs≤ m*(x j).natAbs*R := by
    have val : ((minor x y j i).natAbs:ℝ)≤(m:ℝ)*(x j).natAbs*R := by
      calc
        _ ≤ C*m*X/W := narrow y hy i
        _ = (m:ℝ)*W*r := by dsimp only [r];field_simp
        _ ≤ _ := by gcongr;exact Nat.le_ceil _
    exact_mod_cast val
  have xn : x j≠0 := by intro z;rw [z,Int.natAbs_zero,Nat.cast_zero] at xm;linarith
  have finite := cylinder x j xn prim H R U wedge axis' nar
  have hc : (H:ℝ)≤2*(C*W) := by have h := Nat.ceil_lt_add_one (zero_le_one.trans CW);change (H:ℝ)<_ at h;linarith
  have rc : (R:ℝ)≤2*r := by have h := Nat.ceil_lt_add_one (zero_le_one.trans rp);change (R:ℝ)<_ at h;linarith
  have a : 2*(H:ℝ)+m≤5*(C*W) := by linarith
  have b : 2*(R:ℝ)+1≤5*r := by linarith
  calc
    _ ≤ (2*(H:ℝ)+m)*(2*(R:ℝ)+1)^2 := by exact_mod_cast finite
    _ ≤ (5*(C*W))*(5*r)^2 := by gcongr
    _ = _ := by dsimp only [r];field_simp;norm_num

#print axioms field_scale
#print axioms cylinder
end ThreeCubesResearch.HBMTranslatedCrossCylinder
