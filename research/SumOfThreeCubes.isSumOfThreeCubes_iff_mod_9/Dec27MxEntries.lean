import Dec27MxLarge

/-! Restore each prescribed entry after dividing back by the part of the
leading coefficient supported on the chosen primes. -/
namespace ThreeCubesResearch.GUCone.Approx
open Dec26GCMatrix Matrix

variable {H G z a b t A m J i v D X Y Z : ℤ}

theorem second_entry (hd : IsCoprime (A*m) D) (hj : IsCoprime m J) (na : A≠0)
    (hh : H=A*J) (hH : D*H ≡ -(X+Y) [ZMOD A*m])
    (hv : D^2*v ≡ X*(X+Y) [ZMOD A*m]) (hg : A*m ∣ G)
    (ha : A*m∣a) (ht : m^2∣t)
    (hi : a*z+v=H*i) (hb : b=2*G-H+a-t+i) : D*b ≡ Y [ZMOD m] := by
  have wi : D*i ≡ -X [ZMOD m] := by
    apply cancel_factor na hj
    rw [←hh]
    refine cancel hd ?_
    · have hay := (Int.modEq_zero_iff_dvd.mpr ha).mul_right z
      have e : D*(H*(D*i)) ≡ X*(X+Y) [ZMOD A*m] := by
        rw [show D*(H*(D*i))=D^2*(a*z+v) by rw [hi];ring]
        refine ((hay.add_right v).mul_left (D^2)).trans ?_
        simpa using hv
      refine e.trans ?_
      convert (hH.mul_right (-X)).symm using 1 <;> ring
  have dm : m∣A*m := dvd_mul_left _ _
  have sg := ((Int.modEq_zero_iff_dvd.mpr hg).of_dvd dm).mul_left (2*D)
  have sa := ((Int.modEq_zero_iff_dvd.mpr ha).of_dvd dm).mul_left D
  have st := (Int.modEq_zero_iff_dvd.mpr ((dvd_pow_self m (by decide : 2≠0)).trans ht)).mul_left D
  rw [hb]
  convert ((((sg.sub (hH.of_dvd dm)).add sa).sub st).add wi) using 1 <;> ring

def Match (m D X Y Z : ℤ) (U : Mat) : Prop :=
  ∀ i j : Fin 3, D*U i j ≡ (M X Y Z) i j [ZMOD m]

private theorem in_residue {a b m : ℤ} (h : a ≡ b [ZMOD m]) :
    (a:ZMod m.natAbs)=b :=
  (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h.of_dvd (by simp))

theorem recover (hH : D*H ≡ -(X+Y) [ZMOD m]) (hz : D*z ≡ Z [ZMOD m])
    (hg : m∣G) (ha : m∣a) (ht : m∣t) (hb : D*b ≡ Y [ZMOD m]) :
    Match m D X Y Z (mat H G z a b t) := by
  have sh := in_residue hH
  have sz := in_residue hz
  have sb := in_residue hb
  have sg := in_residue ((Int.modEq_zero_iff_dvd.mpr hg).mul_left D)
  have sa := in_residue ((Int.modEq_zero_iff_dvd.mpr ha).mul_left D)
  have st := in_residue ((Int.modEq_zero_iff_dvd.mpr ht).mul_left D)
  push_cast at sh sz sb sg sa st
  simp only [mul_zero] at sg sa st
  intro i j
  apply Int.ModEq.of_dvd (n:=(m.natAbs:ℤ)) (by simp)
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  fin_cases i <;> fin_cases j <;>
    simp [mat,M,mul_sub,mul_add,mul_neg,mul_left_comm (D:ZMod m.natAbs) 4,
      mul_left_comm (D:ZMod m.natAbs) 3,mul_left_comm (D:ZMod m.natAbs) 2,
      sh,sz,sb,sg,sa,st] <;> ring

end ThreeCubesResearch.GUCone.Approx
