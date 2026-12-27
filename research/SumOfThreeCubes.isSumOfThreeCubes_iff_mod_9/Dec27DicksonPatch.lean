import Dec27DicksonLimits

/-! Simultaneous divisors and integrality of the exchanged factors. -/

namespace ThreeCubesResearch.Dickson
open GUCone.Approx NormGrid
variable {n l m a b d e f : ℤ}

theorem Root.forA (hr : Root n m) (c : IsCoprime m (n*h n l)) :
    ∃ t : ℤ, m ∣ A n l t := by
  have cc : IsCoprime (m.natAbs:ℤ) (n*h n l) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact Int.isCoprime_iff_nat_coprime.mp c
  obtain ⟨z,hz⟩ := hr
  have cz : (z : ZMod m.natAbs)^3 = n := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ m.natAbs).mpr (hz.of_dvd (by simp))
  obtain ⟨i,hi⟩ := inverse_mod cc.of_mul_right_right
  let t := i*ev z (u n l)
  have eq : h n l * t ≡ ev z (u n l) [ZMOD (m.natAbs:ℤ)] := by
    unfold t
    rw [←mul_assoc]
    simpa using hi.mul_right (ev z (u n l))
  have et := (ZMod.intCast_eq_intCast_iff ..).mpr eq
  have en := (ZMod.coe_int_isUnit_iff_isCoprime n m.natAbs).mpr cc.of_mul_right_left
  unfold h L r at et
  simp only [ev,u] at et
  push_cast at et
  refine ⟨t,?_⟩
  have e := rootA (l:=(l:ZMod m.natAbs)) (t:=(t:ZMod m.natAbs)) cz et en
  apply dvd_trans (show m ∣ (m.natAbs:ℤ) by simp)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp only [A,N,left,mid,L,P,r] at *
  push_cast
  simpa using e

theorem step_A (n l : ℤ) (e : a ≡ b [ZMOD m]) :
    A n l a ≡ A n l b [ZMOD m] := by
  have h : mid n l a ≡ mid n l b [ZMOD m] :=
    ((e.pow 2).mul_left _).sub (Int.ModEq.refl _)
  simpa [A,left,N] using (h.pow 3).add_right (n^2*(-L n l)^3)

theorem step_B (n l : ℤ) (e : a ≡ b [ZMOD m]) :
    B n l a ≡ B n l b [ZMOD m] := by
  have h := ((e.pow 2).mul_left (h n l)).add (e.mul_left (u n l).r)
  have j := e.mul_left (u n l).s
  have k := (e.mul_left (u n l).t).add_left 1
  simpa [B,N,side,mul_assoc] using
    (((h.pow 3).add ((j.pow 3).mul_left n)).add ((k.pow 3).mul_left (n^2))).sub
      (((h.mul j).mul k).mul_left (3*n))

theorem transfer (nf : f≠0) (co : IsCoprime (m*f) d)
    (close : e ≡ f [ZMOD f*m]) (dv : d∣e) (md : b ≡ a*d [ZMOD m]) (v : ℤ) :
    ∃ x : ℤ, f*d*x=e*b*v ∧ x ≡ a*v [ZMOD m] := by
  have cf : f ∣ e := (close.of_dvd (dvd_mul_right _ _)).dvd_iff.mpr (dvd_refl _)
  obtain ⟨j,hj⟩ := co.of_mul_left_right.mul_dvd cf dv
  refine ⟨j*b*v,by rw [hj];ring,?_⟩
  have eh : d*j ≡ 1 [ZMOD m] := by
    apply Int.ModEq.mul_left_cancel' nf
    rwa [←mul_assoc,←hj,mul_one]
  apply Int.ModEq.mul_right
  exact (md.mul_left j).trans (by rw [show j*(a*d)=a*(d*j) by ring];simpa using eh.mul_left a)

theorem high_mod (m : ℤ) (hm : m≠0) (x : ℤ) (N : ℕ) :
    ∃ t : ℕ, N ≤ t ∧ (t:ℤ) ≡ x [ZMOD m] := by
  have am := abs_pos.mpr hm
  let T := x%m + (N:ℤ)*|m|
  have h : (N:ℤ) ≤ T :=
    (le_mul_of_one_le_right (by simp : (0:ℤ) ≤ N) (by omega : 1 ≤ |m|)).trans
      (le_add_of_nonneg_left (Int.emod_nonneg x hm))
  refine ⟨T.toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0≤T)]
  refine Int.ModEq.trans ?_ (Int.emod_emod x m : x%m ≡ x [ZMOD m])
  apply Int.modEq_iff_dvd.mpr
  unfold T
  rw [sub_add_cancel_left,dvd_neg]
  exact dvd_mul_of_dvd_right (by simp) _

#print axioms Root.forA
#print axioms transfer
end ThreeCubesResearch.Dickson
