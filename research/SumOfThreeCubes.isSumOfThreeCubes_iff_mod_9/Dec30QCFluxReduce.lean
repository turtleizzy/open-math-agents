import Dec30QCFluxTouch

/-! Cancel common powers of the parameter before applying the determinant. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

structure Row (a : ℚ) (u : S) (d L : ℕ) (H : ℚ) (P Q : Poly) : Prop where
  dp : P.natDegree ≤ d
  dq : Q.natDegree < d
  ip : Whole P
  iq : Whole Q
  bp : ∀ i, |P.coeff i| ≤ H
  bq : ∀ i, |Q.coeff i| ≤ H
  contact : Touch a u (d+L) P Q
  nonzero : Q≠0

theorem Row.pos (s : Row a u d L H P Q) : 0 < d :=
  Nat.pos_of_ne_zero (by have := s.dq; omega)

theorem Row.drop (ha : a≠0)
    (s : Row a u (d+1) L H (X*P) (X*Q)) : Row a u d L H P Q := by
  have hq : Q≠0 := right_ne_zero_of_mul s.nonzero
  have hp := s.dp
  have hd := s.dq
  rw [natDegree_mul X_ne_zero hq,natDegree_X] at hd
  have hpd : P.natDegree ≤ d := by
    by_cases h : P=0
    · simp [h]
    rw [natDegree_mul X_ne_zero h,natDegree_X] at hp
    omega
  refine ⟨hpd,by omega,Whole.divide (d:=1) (by simpa using s.ip),
    Whole.divide (d:=1) (by simpa using s.iq),?_,?_,?_,hq⟩
  · intro i
    simpa only [coeff_X_mul] using s.bp (i+1)
  · intro i
    simpa only [coeff_X_mul] using s.bq (i+1)
  apply Touch.divide ha
  rw [show d+L+1=d+1+L by omega]
  exact s.contact

theorem Row.reduce (ha : a≠0) (hr : PowerSeries.constantCoeff u=0)
    (s : Row a u d L H P Q) :
    ∃ e ≤ d, ∃ R T : Poly, Row a u e L H R T ∧ T.eval 0≠0 := by
  induction d generalizing P Q with
  | zero => exact False.elim ((Nat.lt_irrefl 0) s.pos)
  | succ d ih =>
    by_cases h : Q.eval 0=0
    · have hp := s.contact.constant (by omega) hr
      obtain ⟨R,hR⟩ : X ∣ P := by simpa using (dvd_iff_isRoot (a:=0) (p:=P)).mpr hp
      obtain ⟨T,hT⟩ : X ∣ Q := by simpa using (dvd_iff_isRoot (a:=0) (p:=Q)).mpr h
      rw [hR,hT] at s
      obtain ⟨e,he,A,B,hab⟩ := ih (Row.drop ha s)
      exact ⟨e,by omega,A,B,hab⟩
    exact ⟨_,le_refl _,P,Q,s,h⟩

theorem Row.order (s : Row a u d L H P Q)
    (ha : a≠0) (hb : Branch l m a u v w) (hq : Q.eval 0≠0) :
    L ≤ d+5 := by
  have hd := s.pos
  have hp := s.contact.constant (by omega) hb.root_zero
  have he := s.contact.cubic hb ha
  have eq : X^(d+L-1+1) ∣ E l m P Q := by
    rwa [Nat.sub_add_cancel (by omega : 1≤d+L)]
  have := (order_bound s.dp s.dq.le hd hp hq eq).2 s.dq
  omega

theorem Row.bounds (s : Row a u d L H P Q) :
    mass 1 P ≤ ((d:ℚ)+1)*H ∧ mass 1 Q ≤ ((d:ℚ)+1)*H :=
  ⟨mass_box s.dp s.bp,mass_box s.dq.le s.bq⟩

#print axioms Row.reduce
#print axioms Row.order

end
end Flux

end ThreeCubesResearch.QC
