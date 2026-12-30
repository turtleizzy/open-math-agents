import Dec30QCReturnWeight

/-! A common projective ratio with controlled numerator after every weighted linear combination. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh
variable {n D E H F L V B m l a b c d x y z t u w : ℤ} {A P M U v W : Vec}
variable {i j k r s : ℕ}
variable {α : Weights}

def Link (α : Weights) (i j : ℕ) (x : ℤ) :=
  ∃ y : ℤ, α.l*x=α.m*y ∧ |y| ≤ α.B*(α.L^i*α.V^j)

theorem Link.mono (e : Link α i j x) (h : i ≤ k) : Link α k j x := by
  obtain ⟨a,t,r⟩ := e
  exact ⟨a,t,r.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ α.one h) (pow_nonneg α.pv'.le _))
      α.pb'.le)⟩

theorem Link.neg (e : Link α i j x) : Link α i j (-x) := by
  obtain ⟨a,t,r⟩ := e
  exact ⟨-a,by rw [mul_neg,t,mul_neg],by simpa using r⟩

theorem Link.add (e : Link α i j x) (d : Link α k j y) :
    Link α (max i k+1) j (x+y) := by
  obtain ⟨a,t,h⟩ := e.mono (le_max_left i k)
  obtain ⟨b,w,r⟩ := d.mono (le_max_right i k)
  refine ⟨a+b,by rw [mul_add,t,w,mul_add],?_⟩
  apply ((abs_add_le _ _).trans (add_le_add h r)).trans
  rw [← two_mul,pow_succ',mul_assoc α.L,mul_left_comm α.B α.L]
  exact mul_le_mul_of_nonneg_right ((by decide : (2:ℤ) ≤ 1000).trans α.lc)
    ((abs_nonneg _).trans r)

theorem Link.sub (e : Link α i j x) (d : Link α k j y) :
    Link α (max i k+1) j (x-y) := by
  rw [sub_eq_add_neg]
  exact e.add d.neg

theorem Link.mul (e : Link α i j x) (d : Bnd α k r y) :
    Link α (i+k) (j+r) (x*y) := by
  obtain ⟨a,t,h⟩ := e
  refine ⟨a*y,by rw [← mul_assoc,t,mul_assoc],?_⟩
  rw [abs_mul,pow_add,pow_add]
  exact (mul_le_mul h d (abs_nonneg _) ((abs_nonneg _).trans h)).trans_eq (by ring)

theorem Link.left (e : Link α i j x) (d : Bnd α k r y) :
    Link α (i+k) (j+r) (y*x) := by rw [mul_comm];exact e.mul d

theorem Link.dvd (e : Link α i j x) : α.m ∣ α.l*x := by
  obtain ⟨a,t,_⟩ := e
  exact ⟨a,t⟩

theorem Link.estimate (e : Link α i j x) (h : α.m ≠ 0) (d : α.l*x=α.m*y) :
    |y| ≤ α.B*(α.L^i*α.V^j) := by
  obtain ⟨a,t,r⟩ := e
  rwa [mul_left_cancel₀ h (d.symm.trans t)]

#print axioms Link.add
#print axioms Link.mul
#print axioms Link.estimate

end
end Return

end ThreeCubesResearch.QC
