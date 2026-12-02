import RamifiedMixedSeven

/-! An alternate-pair orbit at the two simultaneous residues of 114. -/
namespace ThreeCubesResearch.RamifiedMixedTargetClass
open RamifiedCancellation RamifiedMixedPrimitive RamifiedMixedSeven

def first : ℕ → ℤ × ℤ
  | 0 => (13433,2742)
  | k+1 => let (U,J) := first k
           (391868347839681254572801*U+24*79989791546224150085880*J,
            79989791546224150085880*U+391868347839681254572801*J)

theorem first_properties (k : ℕ) : let (U,J) := first k;
    (k:ℤ)+13433≤U ∧ 2742≤J ∧ U%42=35 ∧ J%21=12 ∧ U^2+47=24*J^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨U,J⟩ := first k
    obtain ⟨a,b,c,d,e⟩ := ih
    dsimp only [first] at *
    push_cast
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    linear_combination e

def step {R : Type*} [CommRing R] (J : R) (v : R×R) : R×R :=
  ((2*J+3)*v.1+2*(J+2)*v.2,2*(J+1)*v.1+(2*J+3)*v.2)

def orbit (J : ℤ) : ℕ → ℤ × ℤ
  | 0 => (J-3,J)
  | k+1 => step J (orbit J k)

theorem orbit_properties {J : ℤ} (lb : 2742≤J) (J3 : J%3=0) (k : ℕ) :
    let (v,r) := orbit J k
    0<v ∧ J+(k:ℤ)≤r ∧ v%2=(J+1)%2 ∧ r%2=J%2 ∧ r%3=0 ∧ v%3=0 ∧
    (J+1)*v^2-(J+2)*r^2=(J+1)*(J-3)^2-(J+2)*J^2 := by
  induction k with
  | zero => dsimp only [orbit]; exact ⟨by omega,by simp,by omega,rfl,J3,by omega,rfl⟩
  | succ k ih =>
    obtain ⟨a,b,c,d,e,f,g⟩ := ih
    dsimp only [orbit,step]
    push_cast
    set v := (orbit J k).1
    set r := (orbit J k).2
    have rp : 0 < r := by omega
    have ml : 0≤J*r := mul_nonneg (by omega) rp.le
    have mv : 0≤J*v := mul_nonneg (by omega) (by omega)
    refine ⟨by nlinarith,by nlinarith,?_,?_,?_,?_,?_⟩
    · rw [show (2*J+3)*v+2*(J+2)*r=v+2*(J*v+v+(J+2)*r) by ring]; omega
    · rw [show 2*(J+1)*v+(2*J+3)*r=r+2*((J+1)*v+J*r+r) by ring]; omega
    · rw [Int.add_emod,Int.mul_emod,Int.mul_emod _ r,e,f]; simp
    · rw [Int.add_emod,Int.mul_emod,Int.mul_emod _ r,e,f]; simp
    · linear_combination g

private theorem period (J : ZMod 7) (q : (ZMod 7)×(ZMod 7)) (hj : J=5) :
    ((step J)^[7]) q= -q := by subst J; revert q; decide +kernel

private theorem initial : (((step (5:ZMod 7))^[4]) ((5:ZMod 7)-3,5)).2=0 := by decide

theorem seven {J : ℤ} (hJ : (J:ZMod 7)=5) (k : ℕ) : (7:ℤ)∣(orbit J (4+7*k)).2 := by
  let z (w : ℤ×ℤ) : (ZMod 7)×(ZMod 7) := (w.1,w.2)
  have st (w : ℤ×ℤ) : z (step J w)=step (J:ZMod 7) (z w) := by simp [z,step]
  have ind (i j : ℕ) : z (orbit J (i+j))=((step (J:ZMod 7))^[j]) (z (orbit J i)) := by
    induction j with
    | zero => simp
    | succ j ih => rw [show i+(j+1)=i+j+1 by omega]; simp only [orbit,st,ih,Function.iterate_succ_apply']
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1
  change (z (orbit J (4+7*k))).2=0
  induction k with
  | zero =>
    rw [show 4+7*0=0+4 by decide,ind,hJ]
    simpa [z,orbit,hJ] using initial
  | succ k ih =>
    rw [show 4+7*(k+1)=4+7*k+7 by omega,ind,period _ _ hJ]
    simpa using ih


/-- Unbounded third coordinates for every selected first-square input. -/
theorem vertical {u J : ℤ} (lb : 2742≤J) (j21 : J%21=12) (fs : firstSquare u (-1) J)
    (B : ℤ) : ∃ w x y : ℤ, B<w ∧ w≡1 [ZMOD 3] ∧ core u (-1) w≡114 [ZMOD 63] ∧
    x+y=J+1 ∧ core u (-1) w=x^3+y^3+(w-J-2)^3 ∧
    27*core u (-1) w=(u-3)^3+(-6-u)^3+(3*w)^3 := by
  let k := (2*B+1).toNat
  let i := 4+7*k
  let v := (orbit J i).1
  let r := (orbit J i).2
  have J3 : J%3=0 := by omega
  obtain ⟨vp,rp,v2,r2,r3,_,norm⟩ := orbit_properties lb J3 i
  change J+(i:ℤ)≤r at rp
  change v%2=(J+1)%2 at v2
  change r%2=J%2 at r2
  change r%3=0 at r3
  change (J+1)*v^2-(J+2)*r^2=(J+1)*(J-3)^2-(J+2)*J^2 at norm
  have j7 : (J:ZMod 7)=5 := (ZMod.intCast_eq_intCast_iff _ 5 7).2 (by change J%7=5; omega)
  obtain ⟨h,hh⟩ := seven j7 k
  change r=7*h at hh
  let w := (r+J+2)/2
  have wr : 2*w-J-2=r := by dsimp [w]; omega
  have wk : w%21=7 := by omega
  have wh : B<w := by dsimp [i,k] at rp; omega
  have e := (first_iff u (-1) J).1 fs
  have cond : 3*(J-(-1))*v^2=4*residual u (-1)-(J-(-1))^3+(J-2*(-1))^3+
      3*(J-2*(-1))*(2*w-J+2*(-1))^2 := by
    rw [show 2*w-J+2*(-1)=r by omega]
    unfold RamifiedMixedPrimitive.residual; linear_combination 3*norm+4*e
  obtain ⟨x,y,s,out⟩ := (secondary_iff u (-1) w J).2 ⟨v,by exact v2,cond⟩
  have form : core u (-1) w=w^3-6*J^2+5 := by unfold core; linear_combination -e
  have class63 : core u (-1) w≡114 [ZMOD 63] := by
    rw [form]
    have ww : w=7+21*(w/21) := by omega
    have jj : J=12+21*(J/21) := by omega
    nth_rw 1 [ww,jj]
    apply Int.modEq_iff_dvd.2
    exact ⟨10-49*(w/21)-147*(w/21)^2-147*(w/21)^3+48*(J/21)+42*(J/21)^2,by ring⟩
  refine ⟨w,x,y,wh,(show w%3=1 by omega),class63,by omega,?_,?_⟩
  · convert out using 1; ring
  · unfold core; linear_combination (norm_identity u (-1) w).symm

/-- The first coordinate and, for each such coordinate, the third
coordinate can be made independently large on the residue class of 114. -/
theorem independent (B : ℤ) : ∃ u J : ℤ, B<u ∧ IsCoprime (u-3) (-6-u) ∧
    ∀ W : ℤ, ∃ w x y : ℤ, W<w ∧ w≡1 [ZMOD 3] ∧ core u (-1) w≡114 [ZMOD 63] ∧
      x+y=J+1 ∧ core u (-1) w=x^3+y^3+(w-J-2)^3 ∧
      27*core u (-1) w=(u-3)^3+(-6-u)^3+(3*w)^3 := by
  let k := (2*B+1).toNat
  let U := (first k).1
  let J := (first k).2
  let u := (U-3)/2
  obtain ⟨lo,lb,uu,jj,eq⟩ := first_properties k
  change (k:ℤ)+13433≤U at lo
  change U%42=35 at uu
  change U^2+47=24*J^2 at eq
  have rel : 2*u+3=U := by dsimp [u]; omega
  have large : B<u := by dsimp [k] at lo; omega
  have fs : firstSquare u (-1) J := by unfold firstSquare; rw [show 2*u-3*(-1)=U by omega]; linear_combination eq
  have cop : IsCoprime u (-1) := ⟨0,-1,by ring⟩
  have cu := old_pair_coprime cop (show ¬3∣u by omega)
  refine ⟨u,J,large,?_,vertical lb jj fs⟩
  convert cu using 1 <;> ring

theorem numerical_witness :
    let n : ℤ := 7846215012908017816791404028791121801406158471774768117672
    n=core 6715 (-1) 19871015785967378851 ∧ n≡114 [ZMOD 63] ∧
    n=19874637587835780341^3+(-19874637587835777598)^3+19871015785967376107^3 := by decide

end ThreeCubesResearch.RamifiedMixedTargetClass
