import Dec28TriCross

/-! Arbitrarily splitting shared norm factors between three different congruences. -/
namespace ThreeCubesResearch.ThreeNorms

open ResidualTransfer

variable {P M m : ℕ} {d n H X Z Y T a b c : ℤ}

theorem shares (h : FullPairs M m 0 d T H)
    (g : Good n P m) (p : Partition m a b c) (hd : (m:ℤ)∣H)
    (dh : Y^3-n=d*H) (cp : IsCoprime d H) (u v : ℤ) :
    ∃ X Z : ℤ, Shares n Y d H X Z a b c ∧ X+Z ≡ d [ZMOD M] ∧
      3*T^2*(u*X+v*Z)^2 ≤ H*(u^2+u*v+v^2) := by
  have dp : IsCoprime (m:ℤ) d := cp.symm.of_isCoprime_of_dvd_left hd
  have dv : (m:ℤ)∣Y^3-n := by rw [dh];exact dvd_mul_of_dvd_right hd _
  have cy := g.base dv
  obtain ⟨X,Z,norm,pair,mark,ha,hb,hc,dr⟩ := h.partition g p hd dp cy.neg_right cy.neg_right u v
  have db : b∣(m:ℤ) := by rw [p.eq];exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have dc : c∣(m:ℤ) := by rw [p.eq];exact dvd_mul_left ..
  have hx : Q X Z = H := norm
  have hz : Q Z X = H := by rw [←hx];unfold Q;ring
  refine ⟨X,Z,⟨hx,pair,by rw [dh];exact dvd_mul_left ..,ha,?_,?_,?_⟩,mark,dr⟩
  · exact cross hb (by rw [hx];exact db.trans hd) (db.trans dv)
      (cy.of_isCoprime_of_dvd_left db)
  · exact cross hc (by rw [hz];exact dc.trans hd) (dc.trans dv)
      (cy.of_isCoprime_of_dvd_left dc)
  · unfold R
    linear_combination dh - (X+Z)*norm

#print axioms shares

end ThreeCubesResearch.ThreeNorms
