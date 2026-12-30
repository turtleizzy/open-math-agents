import Dec30NXWTop

/-! Construct the polynomial part of a cube root at infinity using successive leading coefficients. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace RigidCube

variable {P Q : ℚ[X]} {m : ℕ} {a : ℚ}

theorem improve (hm : 0 < m) (ha : a≠0) (h : Q.natDegree=m) (l : Q.leadingCoeff=a)
    (u : 2*m≤(P-Q^3).natDegree) (v : (P-Q^3).natDegree<3*m) :
    ∃ T : ℚ[X], T.natDegree=m ∧ T.leadingCoeff=a ∧ (P-T^3).natDegree<(P-Q^3).natDegree := by
  let R := P-Q^3
  have qr : Q≠0 := by intro i;rw [i,natDegree_zero] at h;omega
  have dr : 2*m≤R.natDegree := u
  have br : R.natDegree<3*m := v
  have rr : R≠0 := by intro i;rw [i,natDegree_zero] at dr;omega
  let d := R.leadingCoeff/(3*a^2)
  have dn : d≠0 := div_ne_zero (leadingCoeff_ne_zero.mpr rr) (by positivity)
  let S := top d (R.natDegree-2*m)
  obtain ⟨sn,sd,sl⟩ := top_facts dn (R.natDegree-2*m)
  have ks : S.natDegree=R.natDegree-2*m := sd
  have ls : S.leadingCoeff=d := sl
  have t : S.natDegree<Q.natDegree := by omega
  obtain ⟨i,j⟩ := add_small t
  obtain ⟨p,q⟩ := correction qr (show S≠0 from sn) t
  have x : ((Q+S)^3-Q^3).natDegree=R.natDegree := by omega
  have y : ((Q+S)^3-Q^3).leadingCoeff=R.leadingCoeff := by
    rw [q,l,ls]
    unfold d
    field_simp
  refine ⟨Q+S,i.trans h,j.trans l,?_⟩
  have r := drop x y (by omega)
  rw [show R-((Q+S)^3-Q^3)=P-(Q+S)^3 by unfold R;ring] at r
  exact r

theorem polish (hm : 0 < m) (ha : a≠0)
    (b : ℕ) (h : Q.natDegree=m) (l : Q.leadingCoeff=a)
    (u : (P-Q^3).natDegree≤b) (v : b<3*m) :
    ∃ T : ℚ[X], T.natDegree=m ∧ (P-T^3).natDegree<2*m := by
  induction b generalizing Q with
  | zero => exact ⟨Q,h,by omega⟩
  | succ b ih =>
    rcases lt_or_ge (P-Q^3).natDegree (2*m) with i|i
    · exact ⟨Q,h,i⟩
    obtain ⟨T,j,k,z⟩ := improve hm ha h l i (by omega)
    exact ih j k (by omega) (by omega)

theorem approximate (hm : 0 < m) (ha : a≠0) (h : P.natDegree=3*m)
    (l : P.leadingCoeff=a^3) :
    ∃ T : ℚ[X], T.natDegree=m ∧ (P-T^3).natDegree<2*m := by
  obtain ⟨_,i,j⟩ := top_facts ha m
  have k := drop (P:=P) (Q:=(top a m)^3) (by rw [natDegree_pow,i,h])
    (by rw [leadingCoeff_pow,j,l]) (by omega)
  exact polish hm ha _ i j (le_refl _) (by omega)

#print axioms improve
#print axioms approximate
end RigidCube

end ThreeCubesResearch.NX
