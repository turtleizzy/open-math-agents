import Dec26LiftNorm

/-! Two quadratic equations in six coefficients. Fix the determinant
of the last four coefficients, then solve the other two by Cramer's rule. -/
namespace ThreeCubesResearch.NormLift

def bil (s t x y : ℤ) : ℤ := (2*x-y)*s + (2*y-x)*t
def row (n u v a b c d : ℤ) := bil u v a b + n*form c d
def tail (u v a b c d : ℤ) := bil u v c d + form a b

variable {n m a b c d u v k j g : ℤ}

theorem bil_congr {u' v' x y : ℤ}
    (hu : u ≡ u' [ZMOD m]) (hv : v ≡ v' [ZMOD m])
    (ha : a ≡ x [ZMOD m]) (hb : b ≡ y [ZMOD m]) :
    bil u v a b ≡ bil u' v' x y [ZMOD m] :=
  (((ha.mul_left 2).sub hb).mul hu).add (((hb.mul_left 2).sub ha).mul hv)

theorem row_congr {u' v' x y z w : ℤ}
    (hu : u ≡ u' [ZMOD m]) (hv : v ≡ v' [ZMOD m])
    (ha : a ≡ x [ZMOD m]) (hb : b ≡ y [ZMOD m])
    (hc : c ≡ z [ZMOD m]) (hd : d ≡ w [ZMOD m]) :
    row n u v a b c d ≡ row n u' v' x y z w [ZMOD m] :=
  (bil_congr hu hv ha hb).add ((form_congr hc hd).mul_left n)

theorem tail_congr {u' v' x y z w : ℤ}
    (hu : u ≡ u' [ZMOD m]) (hv : v ≡ v' [ZMOD m])
    (ha : a ≡ x [ZMOD m]) (hb : b ≡ y [ZMOD m])
    (hc : c ≡ z [ZMOD m]) (hd : d ≡ w [ZMOD m]) :
    tail u v a b c d ≡ tail u' v' x y z w [ZMOD m] :=
  (bil_congr hu hv hc hd).add (form_congr ha hb)

theorem prim_of_row (h : row n u v a b c d ≡ 1 [ZMOD m]) : Primitive m a b c d := by
  intro p hp hm ha hb hc hd
  have ht := (row_congr (.refl u) (.refl v) (Int.modEq_zero_iff_dvd.mpr ha)
    (Int.modEq_zero_iff_dvd.mpr hb) (Int.modEq_zero_iff_dvd.mpr hc)
    (Int.modEq_zero_iff_dvd.mpr hd) (n:=n)).symm.trans (h.of_dvd hm)
  have h1 := Int.modEq_iff_dvd.mp ht
  apply (Nat.prime_iff_prime_int.mp hp).not_isUnit
  exact isUnit_of_dvd_one (by simpa [row,bil,form] using h1)

theorem cramer (hg : a*d-b*c=g) (h : row n u v a b c d ≡ 1 [ZMOD 3*m*g])
    (h' : tail u v a b c d ≡ 0 [ZMOD 3*m*g]) :
    ∃ U V : ℤ, row n U V a b c d=1 ∧ tail U V a b c d=0 ∧
      u ≡ U [ZMOD m] ∧ v ≡ V [ZMOD m] := by
  obtain ⟨i,hi⟩ := Int.modEq_iff_dvd.mp h
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp h'
  let s := (2*d-c)*i-(2*b-a)*j
  let t := (2*a-b)*j-(2*c-d)*i
  refine ⟨u+m*s,v+m*t,?_,?_,Int.modEq_iff_dvd.mpr ⟨s,by ring⟩,
    Int.modEq_iff_dvd.mpr ⟨t,by ring⟩⟩
  · unfold row bil at hi ⊢
    dsimp [s,t]
    linear_combination -hi+3*m*i*hg
  · unfold tail bil at hj ⊢
    dsimp [s,t]
    linear_combination -hj+3*m*j*hg

theorem lift_residue (hn : 3*m*g ≠ 0)
    (ht : a*d-b*c ≡ g [ZMOD 3*m*g])
    (h : row n u v a b c d ≡ 1 [ZMOD 3*m*g])
    (h' : tail u v a b c d ≡ 0 [ZMOD 3*m*g]) :
    ∃ U V A B C D : ℤ, A*D-B*C=g ∧ row n U V A B C D=1 ∧ tail U V A B C D=0 ∧
      u ≡ U [ZMOD m] ∧ v ≡ V [ZMOD m] ∧ a ≡ A [ZMOD m] ∧ b ≡ B [ZMOD m] ∧
      c ≡ C [ZMOD m] ∧ d ≡ D [ZMOD m] := by
  obtain ⟨A,B,C,D,he,ha,hb,hc,hd⟩ := determinant hn (prim_of_row h) ht
  obtain ⟨U,V,hU,hV,hu,hv⟩ := cramer he
    ((row_congr (.refl _) (.refl _) ha hb hc hd).symm.trans h)
    ((tail_congr (.refl _) (.refl _) ha hb hc hd).symm.trans h')
  have dv : m ∣ 3*m*g := ⟨3*g,by ring⟩
  exact ⟨U,V,A,B,C,D,he,hU,hV,hu,hv,ha.of_dvd dv,hb.of_dvd dv,hc.of_dvd dv,hd.of_dvd dv⟩

#print axioms lift_residue

end ThreeCubesResearch.NormLift
