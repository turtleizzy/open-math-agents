import Dec28SAResidues

/-!
A necessary condition on any row and a sufficient condition for all
three integrality equations on the mixed branch.
-/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D a b r Y d : ℤ} {U : Vec ℤ} {M V : Eis}

theorem base_dvd (h : Data n C D U) (w : Row n C D r Y d M V U) :
    A n C D ∣ r*B n C D r := by
  obtain ⟨j,hj⟩ := w.recover h.anonzero
  apply (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
  refine ⟨j^2,?_⟩
  apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
  linear_combination w.base + (A n C D)^2*hj

theorem Normalized.necessary (s : Normalized n k C D U)
    (w : Row n C D r Y d M V U) : A n C D ∣ 3*r*(C+r^2) := by
  apply (s.coprime_C_A.symm.pow_right (n:=2)).dvd_of_dvd_mul_left
  rw [show C^2*(3*r*(C+r^2)) = r*B n C D r + A n C D*r by unfold B A; ring]
  exact dvd_add (base_dvd s.data w) (dvd_mul_right ..)

theorem base_select (h : Data n C D U) (root : D ∣ C+3*r^2)
    (dv : A n C D ∣ r*B n C D r) :
    ∃ Y : ℤ, C*A n C D ^ 2 + 3*r^2*B n C D r ^ 2 = D*A n C D ^ 2*Y := by
  obtain ⟨j,hj⟩ := dv
  have cp : D ∣ B n C D r - A n C D := by
    rw [show B n C D r-A n C D=C^2*(C+3*r^2)-D*(2*n*D^2) by unfold B A; ring]
    exact dvd_sub (dvd_mul_of_dvd_right root _) (dvd_mul_right ..)
  have e : r ≡ j [ZMOD D] := by
    apply cancel_mod h.coprime_A
    rw [← hj,mul_comm (A n C D) r]
    exact (Int.modEq_iff_dvd.mpr cp).mul_left r
  obtain ⟨Y,hy⟩ := (((e.pow 2).mul_left 3).add_left C).dvd_iff.mp root
  refine ⟨Y,?_⟩
  linear_combination (A n C D)^2*hy + 3*(r*B n C D r + A n C D*j)*hj

theorem norm_base (n C D r : ℤ) :
    N n (G n C D r) = A n C D ^ 2*W n C D +
      3*C^2*((r*B n C D r)^2 - A n C D*(r*B n C D r)*r + (A n C D*r)^2) := by
  simp only [N,G,W,A,B]
  ring

theorem factor_select (h : Data n C D U) (root : D ∣ C+3*r^2)
    (dv : A n C D ∣ r*B n C D r) :
    ∃ d : ℤ, N n (G n C D r) = A n C D ^ 2*(D^3*d) := by
  obtain ⟨j,hj⟩ := dv
  have ha : A n C D ^ 2 ∣ N n (G n C D r) :=
    ⟨W n C D + 3*C^2*(j^2-j*r+r^2),by rw [norm_base,hj]; ring⟩
  obtain ⟨d,hd⟩ := (h.coprime_A.symm.pow_left.pow_right).mul_dvd ha (norm_D n root)
  exact ⟨d,by rw [hd,mul_assoc]⟩

/-- On the factor a impose the shifted root, on b impose the zero residue. -/
structure Branch (n k C D a b : ℤ) (U : Vec ℤ) : Prop where
  seed : Normalized n k C D U
  product : A n C D = a*b
  cop : IsCoprime a b
  part : a ∣ Aone n k

def Hit (C D a b r : ℤ) : Prop := D ∣ C+3*r^2 ∧ a ∣ C+r^2 ∧ b ∣ r

theorem Pieces.branch (p : Pieces n k a b) (s : Normalized n k C D U) :
    Branch n k C D a b U :=
  ⟨s,p.product s,p.coprime s,scaleTwo n ^ 3,by rw [← p.first,_root_.mul_comm]⟩

theorem Branch.base (s : Branch n k C D a b U) (h : Hit C D a b r) :
    A n C D ∣ r*B n C D r := by
  obtain ⟨j,hj⟩ := h.2.1
  obtain ⟨m,hm⟩ := h.2.2
  have e : B n C D r = a*(3*C^2*j-b) := by
    rw [show B n C D r = 3*C^2*(C+r^2) - A n C D by unfold B A; ring,hj,s.product]
    ring
  exact ⟨m*(3*C^2*j-b),by rw [e,hm,s.product]; ring⟩

theorem Branch.row (s : Branch n k C D a b U) (h : Hit C D a b r) :
    ∃ Y d : ℤ, ∃ V : Eis, Row n C D r Y d 1 V U := by
  have dv := s.base h
  obtain ⟨Y,hy⟩ := base_select s.seed.data h.1 dv
  obtain ⟨d,hd⟩ := factor_select s.seed.data h.1 dv
  obtain ⟨V,hv⟩ := s.seed.psi_mixed s.product s.cop s.part h.2.1 h.2.2
  exact ⟨Y,d,V,row_of_equations s.seed.data hy (by simpa using hd) hv⟩

theorem Branch.primitive (s : Branch n k C D a b U) (h : Hit C D a b r) :
    IsCoprime a r := by
  have ac := s.seed.coprime_C_A.symm.of_isCoprime_of_dvd_left (show a ∣ A n C D from ⟨b,s.product⟩)
  have e : -C ≡ r^2 [ZMOD a] := by
    rw [Int.modEq_iff_dvd,sub_neg_eq_add,add_comm]
    exact h.2.1
  have q := cop_mod ac.neg_right e
  rw [sq] at q
  exact q.of_mul_right_left

/-- The selected factor divides every integer clearing the denominator of r/A. -/
theorem Branch.denominator (s : Branch n k C D a b U) (h : Hit C D a b r) (j : ℤ) :
    A n C D ∣ j*r ↔ a ∣ j := by
  rw [s.product]
  constructor
  · intro d
    exact (s.primitive h).dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right ..) d)
  exact fun d => mul_dvd_mul d h.2.2

#print axioms Normalized.necessary
#print axioms base_select
#print axioms norm_base
#print axioms factor_select
#print axioms Branch.row
#print axioms Branch.denominator

end ThreeCubesResearch.CubicBalance.SkewAlgebra
