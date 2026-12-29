import Dec29RadixTest
import Dec29RadixLift

/-! Exact set of primes passing the scalar tests on a rational tangent lift. -/
namespace ThreeCubesResearch.Radix

variable {q p : ℕ} {A B D : ℤ} {x y : Digits 2} {u : Digits q}

theorem Track.square (t : Track D A u) (j : ℕ) :
    (q:ℤ)^j ∣ D^2*u.val j^2-A^2 := by
  rw [←mul_pow,sq_sub_sq]
  exact dvd_mul_of_dvd_right (t j) _

theorem Track.meets (t : Track D A x) (s : Track D A u) (cop : IsCoprime D 2)
    (hq : 2 ∣ q) : Meets x u := by
  intro j
  refine ⟨j,j,le_rfl,le_rfl,?_⟩
  apply (show IsCoprime ((2:ℤ)^j) (D^2) from cop.symm.pow_left.pow_right).dvd_of_dvd_mul_left
  rw [show D^2*(x.val j^2-u.val j^2)=(D^2*x.val j^2-A^2)-(D^2*u.val j^2-A^2) by ring]
  have d : (2:ℤ) ∣ (q:ℤ) := by exact_mod_cast hq
  exact dvd_sub (by simpa using t.square j) ((pow_dvd_pow_of_dvd d _).trans (s.square j))

theorem scaled_weights (hp : Nat.Prime p) (h : ¬ (p:ℤ) ∣ D) :
    Weights p (D^2) ((p:ℤ)*D^2) := by
  have pr := Nat.prime_iff_prime_int.mp hp
  have h₂ : ¬ (p:ℤ) ∣ D^2 := fun d => h (pr.dvd_of_dvd_pow d)
  refine ⟨h₂,dvd_mul_right _ _,fun d => h₂ ?_⟩
  rw [pow_two (p:ℤ)] at d
  exact (mul_dvd_mul_iff_left pr.ne_zero).mp d

theorem Track.test (t : Track D A x) (s : Track D B y) (hp : Nat.Prime p)
    (h : ¬ (p:ℤ) ∣ D) : Test p x y := by
  intro H _
  let v := A^2+(p:ℤ)*B^2
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (H*(|D^2| +|(p:ℤ)*D^2| +|v|)) (by decide : (1:ℤ)<2)
  refine ⟨j,_,_,v,scaled_weights hp h,?_,hj⟩
  rw [show D^2*x.val j^2+p*D^2*y.val j^2-v =
    (D^2*x.val j^2-A^2)+p*(D^2*y.val j^2-B^2) by dsimp [v];ring]
  have e := dvd_add (t.square j) (dvd_mul_of_dvd_right (s.square j) (p:ℤ))
  simpa using e

theorem Track.test_iff (t : Track D A x) (s : Track D B y) (hp : Nat.Prime p)
    (ca : IsCoprime D A) : Test p x y ↔ ¬ (p:ℤ) ∣ D := by
  refine ⟨?_,t.test s hp⟩
  intro test bad
  have pr := Nat.prime_iff_prime_int.mp hp
  have hA : ¬ (p:ℤ) ∣ A := by
    intro d
    obtain ⟨a,b,h⟩ := ca
    exact pr.not_dvd_one (h ▸ dvd_add (dvd_mul_of_dvd_right bad a) (dvd_mul_of_dvd_right d b))
  let H := |A^2| +|B^2| +|D^2|
  have ha : 0 < |A^2| := abs_pos.mpr (pow_ne_zero _ (fun eq => hA (by simp [eq])))
  have pos : 0 < H := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ha (abs_nonneg _)) (abs_nonneg _)
  obtain ⟨j,c,d,h,w,e,lt⟩ := test H pos
  have ne : c*A^2+d*B^2-h*D^2 ≠ 0 := fun z => hA (w.reduce hp bad (sub_eq_zero.mp z)).1
  have dv : (2:ℤ)^j ∣ c*A^2+d*B^2-h*D^2 := by
    rw [show c*A^2+d*B^2-h*D^2 =
      D^2*(c*x.val j^2+d*y.val j^2-h)-(c*(D^2*x.val j^2-A^2)+d*(D^2*y.val j^2-B^2)) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right e _) (dvd_add
      (dvd_mul_of_dvd_right (by simpa using t.square j) _)
      (dvd_mul_of_dvd_right (by simpa using s.square j) _))
  exact lt.not_ge ((Int.le_of_dvd (abs_pos.mpr ne) ((dvd_abs ..).mpr dv)).trans (coeff_bound _ _ _ _ _ _))

#print axioms Track.meets
#print axioms Track.test_iff

end ThreeCubesResearch.Radix
