import Dec27CyOne

/-! A single complex determinant for the signed integer representation problem. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

variable {r : ℝ} {n a b : ℤ} {A B C : Vec ℤ}

theorem real_error (hr : r^3=n)
    (hl : (triple n A B C).s= -(a*b)) (hq : (triple n A B C).t=0) :
    (form r a b A B C).det-wanted r a b=↑(defect n a b A B C) := by
  rw [evaluation hr,hl,hq]
  unfold wanted
  push_cast
  ring

theorem system_iff (hn : ReciprocalPlane.Noncube n) (hr : r^3=n)
    (ha : Allowed n a) (hb : Allowed n b) (hA : a∣N n A) (hB : b∣N n B) :
    System n a b 1 A B C ↔ (form r a b A B C).det=wanted r a b := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    have l := h.lin
    rw [mul_one] at l
    rw [real_error hr l h.quad,h.balance,Int.cast_zero]
  intro h
  have h1 : a≠0 := by have := ha.1;omega
  have h2 : b≠0 := by have := hb.1;omega
  obtain ⟨l,q⟩ := scaled_coeffs hn hr h1 h2 (A:=A) (B:=B) (C:=C)
    (by rw [h,sub_self,Complex.zero_im])
  refine ⟨ha,hb,hA,hB,by rw [mul_one];exact l,q,?_⟩
  have z := real_error hr l q
  rw [h,sub_self] at z
  exact_mod_cast z.symm

def Pattern (n : ℤ) (r : ℝ) : Prop :=
  ∃ (a b : ℤ) (A B C : Vec ℤ), Allowed n a ∧ Allowed n b ∧ a∣N n A ∧ b∣N n B ∧
    (form r a b A B C).det=wanted r a b

theorem criterion (hn : ReciprocalPlane.Noncube n) (hr : r^3=n) :
    SumOfThreeCubes.IsSumOfThreeCubes n ↔ Pattern n r := by
  rw [ThreeFactors.criterion hn]
  constructor
  · rintro ⟨a,b,A,B,C,h⟩
    exact ⟨a,b,A,B,C,h.left,h.right,h.divA,h.divB,
      (system_iff hn hr h.left h.right h.divA h.divB).mp h⟩
  rintro ⟨a,b,A,B,C,ha,hb,hA,hB,h⟩
  exact ⟨a,b,A,B,C,(system_iff hn hr ha hb hA hB).mpr h⟩

#print axioms criterion

end
end ThreeCubesResearch.CycleMatrix
