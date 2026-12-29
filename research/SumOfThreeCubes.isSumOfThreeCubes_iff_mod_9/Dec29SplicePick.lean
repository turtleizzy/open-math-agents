import Dec29SpliceParts
import Dec29SpliceWeights

/-! Coprimality and compatibility of interpolation from one depth to the next. -/
namespace ThreeCubesResearch.Splice

open Stride

variable {D E G B a b : ℤ} {L j : ℕ}

theorem Weights.delta {G' B' a' b' : ℤ}
    (u : Weights D E G B a b) (v : Weights D E G' B' a' b')
    (dg : IsCoprime D G) (be : IsCoprime B E) (bg : IsCoprime B G)
    (g : G∣G') (p : B∣B') : G*B ∣ a'-a ∧ G*B ∣ b'-b := by
  have hb : G∣b'-b := dvd_sub (g.trans v.right) u.right
  have ha : B∣a'-a := dvd_sub ((p.trans (dvd_pow_self B' (by decide : 2≠0))).trans v.left)
    ((dvd_pow_self B (by decide : 2≠0)).trans u.left)
  constructor
  · refine bg.symm.mul_dvd (dg.symm.dvd_of_dvd_mul_left ?_) ha
    rw [show D*(a'-a)=(b'-b)*(-E) by linear_combination v.eq-u.eq]
    exact dvd_mul_of_dvd_left hb _
  · refine bg.symm.mul_dvd hb (be.dvd_of_dvd_mul_left ?_)
    rw [show E*(b'-b)=(a'-a)*(-D) by linear_combination v.eq-u.eq]
    exact dvd_mul_of_dvd_left ha _

variable (P : Parts D.natAbs L)

theorem Parts.data (h : IsCoprime D E) (j : ℕ) :
    IsCoprime D (P.G j:ℤ) ∧ IsCoprime (P.B j:ℤ) E ∧ IsCoprime (P.B j:ℤ) (P.G j:ℤ) := by
  obtain ⟨m,k⟩ := P.sup j
  have b := P.cop j
  have t := Int.isCoprime_iff_nat_coprime.mp h
  simp only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  exact ⟨b,Nat.Coprime.of_dvd_left k (t.pow_left m),Nat.Coprime.of_dvd_left k (b.pow_left m)⟩

theorem Parts.weight (h : IsCoprime D E) (d : 1< D.natAbs) (j : ℕ) :
    ∃ a b, Weights D E (P.G j) (P.B j) a b := by
  obtain ⟨dg,be,bg⟩ := P.data h j
  have z : E≠0 := by
    intro w
    have u := Int.isCoprime_iff_nat_coprime.mp h
    simp [Nat.Coprime,w] at u
    omega
  have ub : 0< P.G j*P.B j := by rw [P.eq];exact modulus_pos _
  have g : 0< P.G j := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at ub;omega)
  have b : 0< P.B j := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at ub;omega)
  exact weights (by exact_mod_cast g) (by exact_mod_cast b) z h dg be bg

#print axioms Weights.delta
#print axioms Parts.weight

end ThreeCubesResearch.Splice
