import Dec28XSTriScale

/-! Global constants for all admissible target integers. -/
namespace ThreeCubesResearch.XS.Tri

theorem zero_start (r : ℕ) (n : ℤ) (h : 9∣n) : Strong n (r+29) (r+1) := by
  induction r using Nat.strong_induction_on generalizing n with
  | h r ih =>
    by_cases low : r<2
    · have a : Admissible n := by unfold Admissible Int.ModEq; omega
      exact ((fixed_surplus n).mp a 1 (by decide)).weaken (by omega) (by omega)
    by_cases deep : 243∣n
    · obtain ⟨a,ha⟩ := deep
      rw [show n=27*(9*a) by omega]
      exact (ih (r-2) (by omega) (9*a) (dvd_mul_right _ _)).scale.weaken (by omega) (by omega)
    exact bounded_start (b:= -1) (by decide) (by norm_num; omega) deep r

theorem five_start (r : ℕ) {n : ℤ}
    (h : 9∣n ∨ 9∣n-1 ∨ 9∣n+1 ∨ 9∣n-2 ∨ 9∣n+2) :
    Strong n (r+29) (r+1) := by
  rcases h with e|e|e|e|e
  · exact zero_start r n e
  · exact (double_unit (Or.inl rfl) e (k:=r/10+1) (by omega)).weaken (by omega) (by omega)
  · exact (double_unit (Or.inr rfl) (by omega : 9∣n-(-1)) (k:=r/10+1) (by omega)).weaken
      (by omega) (by omega)
  · exact bounded_start (b:=1) (by decide) (by norm_num; omega) (by omega) r
  · have p := bounded_start (n:= -n) (b:=1) (by decide) (by norm_num; omega) (by omega) r
    simpa using p.neg

theorem three_seeds {n : ℤ} (h : 9∣n-3) :
    ∃ t : ℤ, Seed 2 n t 1 ∧ loss 2 (allowance 2 t) (2*t^2)<3^9 := by
  rcases (by omega : 27∣n-3 ∨ 27∣n-12 ∨ 27∣n+6) with e|e|e
  · exact ⟨1,⟨by decide,by decide,1,by decide,by decide,by norm_num; omega⟩,by decide⟩
  · exact ⟨-2,⟨by decide,by decide,-5,by decide,by decide,by norm_num; omega⟩,by decide⟩
  · exact ⟨4,⟨by decide,by decide,43,by decide,by decide,by norm_num; omega⟩,by decide⟩

theorem three_start {n : ℤ} (h : 9∣n-3) {k M : ℕ} (large : k+11≤M) :
    Strong n ((4*k+5)*M+10*k+20) (3*(k+1)*M+1) := by
  obtain ⟨t,s,base⟩ := three_seeds h
  obtain ⟨w⟩ := taylor (k+2) (by omega)
  obtain ⟨d,u,p,unit⟩ := order_three w.nz
  have small := w.order_bound (d:=d) (by omega) ⟨u,p⟩
  have pm := Nat.le_mul_of_pos_left M (show 0<k+1 by omega)
  obtain ⟨x,y,g⟩ := s.solve (D:=2*((k+1)*M)) (N:=n) (by omega)
    (by rw [sub_self]; exact dvd_zero _)
  have v := high_pair_margin w p unit g (by omega : 9+d+1≤M)
    (bounded_loss k (by have := allowance_pos 2 t; omega) (by decide) base)
  exact v.weaken (by omega) (by rw [Nat.mul_assoc 3])

theorem absolute (n : ℤ) :
    Admissible n ↔ ∀ k M : ℕ, k+11≤M → Strong n ((4*k+5)*M+10*k+20) (3*(k+1)*M+1) := by
  constructor
  · intro h k M large
    unfold Admissible Int.ModEq at h
    by_cases p : 9∣n-3
    · exact three_start p large
    by_cases q : 9∣-n-3
    · simpa using (three_start q large).neg
    exact (five_start (n:=n) (3*(k+1)*M) (by omega)).weaken (by nlinarith) le_rfl
  · intro g
    obtain ⟨x,y,z,h⟩ := g 0 11 (by decide)
    exact admissible_of_level ((pow_dvd_pow (3:ℤ) (by decide : 2≤75+34)).trans (h 75 (by decide)))

theorem absolute_square (n : ℤ) :
    Admissible n ↔ ∀ k : ℕ, Strong n (4*k^2+59*k+75) (3*k^2+36*k+34) := by
  constructor
  · intro h k
    exact ((absolute n).mp h k (k+11) le_rfl).weaken
      (le_of_eq (by ring)) (le_of_eq (by ring))
  · intro g
    obtain ⟨x,y,z,h⟩ := g 0
    exact admissible_of_level ((pow_dvd_pow (3:ℤ) (by decide : 2≤75+34)).trans (h 75 (by decide)))

#print axioms five_start
#print axioms three_start
#print axioms absolute
#print axioms absolute_square
end ThreeCubesResearch.XS.Tri
