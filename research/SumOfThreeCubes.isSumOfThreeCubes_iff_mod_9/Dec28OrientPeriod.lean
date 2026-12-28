import Dec28OrientAlign

/-! A uniform exponent makes every chosen factor congruent to one. -/
namespace ThreeCubesResearch.ResidualTransfer

open EisensteinResidual QuadraticAlgebra

variable {P M i j : ℕ} {b : ℤ} {A : Eis}

def cycleBound (M : ℕ) := (M*M).factorial

theorem cycleBound_pos (M : ℕ) : 0<cycleBound M := Nat.factorial_pos _

theorem period_of_pair (r : Range b P M) (h : Good b P A.norm)
    (l : i<j) (hj : j≤M*M) (e : tag M (A^i)=tag M (A^j)) :
    Rel M (A^cycleBound M) 1 := by
  obtain ⟨V,_,g⟩ := inverse r h
  have a : Rel M (A^i*V^i) 1 := by simpa only [mul_pow,one_pow] using g.pow i
  have u := (same e).symm.mul (Rel.refl (V^i))
  rw [show A^j*V^i=A^(j-i)*(A^i*V^i) by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel l.le]] at u
  have v := ((Rel.refl (A^(j-i))).mul a).symm.trans (u.trans a)
  rw [mul_one] at v
  obtain ⟨t,ht⟩ := Nat.dvd_factorial (by omega : 0<j-i) (by omega : j-i≤M*M)
  unfold cycleBound
  rw [ht,pow_mul]
  simpa only [one_pow] using v.pow t

theorem orient_period (r : Range b P M) (h : Good b P A.norm) :
    Rel M (A^cycleBound M) 1 := by
  have : NeZero M := ⟨r.pos.ne'⟩
  obtain ⟨i,j,d,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (M*M+1) => tag M (A^t.val)) (by simp [ZMod.card])
  rcases lt_or_gt_of_ne d with l|l
  · exact period_of_pair r h l (Nat.le_of_lt_succ j.isLt) e
  exact period_of_pair r h l (Nat.le_of_lt_succ i.isLt) e.symm

#print axioms orient_period

end ThreeCubesResearch.ResidualTransfer
