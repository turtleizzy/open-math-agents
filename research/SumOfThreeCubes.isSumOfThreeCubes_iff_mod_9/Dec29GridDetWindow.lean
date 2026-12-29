import Dec29GridDetShort
import Dec29GridDetCriterion

/-! The signed conjecture with a strict inequality on a congruence class. -/
namespace ThreeCubesResearch.GridDet

open NormGrid EisensteinResidual QuadraticAlgebra SumOfThreeCubes

variable {n a : ℤ} {q : Eis} {A : Vec ℤ} {B : Vec Eis}

variable {m b g : ℤ} {k : ℕ}

structure Window (n m : ℤ) (q : Eis) (A : Vec ℤ) (B : Vec Eis) (a b g : ℤ) : Prop where
  ne : q ≠ 0
  div : q ∣ N (n:Eis) B
  linear : (mul n A (R n B)).s=q.norm*a
  quad : (mul n A (R n B)).t=q.norm*b
  cubic : error n q A B=3*q.norm^2*(n*g)
  first_mod : m∣a-1
  second_mod : 2*m∣b
  third_mod : (2*m)^2∣g

theorem window_of_grid {d : ℤ} (h : GridAt n q A B d) (hd : m∣d-1) :
    Window n m q A B d 0 0 := by
  refine ⟨h.nonzero,h.div_col,h.linear_coeff,by rw [h.quadratic_coeff,mul_zero],?_,
    hd,dvd_zero _,dvd_zero _⟩
  simp [error,h.norm_eq]

theorem window_value (h : Window n m q A B a b g) :
    value n q A B=(n:ℚ)^2*cost n a b g := by
  have hq : (q.norm:ℚ)≠0 := by exact_mod_cast (EisensteinResidual.norm_pos h.ne).ne'
  unfold value second balance
  rw [h.linear,h.quad,h.cubic]
  push_cast
  rw [mul_div_cancel_left₀ _ hq,mul_div_cancel_left₀ _ hq,
    mul_div_cancel_left₀ _ (mul_ne_zero (by decide : (3:ℚ)≠0) (pow_ne_zero _ hq)),cost_formula]

theorem window_restore (hm : m=2^k) (hp : 4 ≤ m) (hn : n≠0)
    (h : Window n m q A B a b g) (hc : cost n a b g < 27*(m-1)^6) :
    GridAt n q A B 1 := by
  obtain ⟨rfl,rfl,rfl⟩ := (short_iff hm hp hn h.first_mod h.second_mod h.third_mod).mp hc
  exact restore h.ne h.div h.linear (by simpa using h.quad) (by simpa using h.cubic)

def Small (n m : ℤ) : Prop :=
  ∃ (q : Eis) (A : Vec ℤ) (B : Vec Eis) (a b g : ℤ), q.norm ≤ twistBound n ∧
    Window n m q A B a b g ∧ cost n a b g < 27*(m-1)^6

theorem small_iff (hm : m=2^k) (hp : 4 ≤ m) (hn : ¬∃ t : ℤ, t^3=n) :
    IsSumOfThreeCubes n ↔ Small n m := by
  have hn' : n≠0 := fun e => hn ⟨0,by simp [e]⟩
  rw [NormGrid.pointwise hn]
  constructor
  · rintro ⟨q,A,B,hb,h⟩
    have hh := window_of_grid (at_one.mpr h) (by simp : m∣(1:ℤ)-1)
    exact ⟨q,A,B,1,0,0,hb,hh,
      (short_iff hm hp hn' hh.first_mod hh.second_mod hh.third_mod).mpr ⟨rfl,rfl,rfl⟩⟩
  rintro ⟨q,A,B,a,b,g,hb,h,hc⟩
  exact ⟨q,A,B,hb,at_one.mp (window_restore hm hp hn' h hc)⟩

theorem small_criterion (hm : m=2^k) (hp : 4 ≤ m) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → (¬∃ a : ℤ, a^3=n) → Small n m := by
  rw [criterion]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hn =>
    (pointwise hn).symm.trans (small_iff hm hp hn)

#print axioms window_of_grid
#print axioms window_value
#print axioms window_restore
#print axioms small_iff
#print axioms small_criterion

end ThreeCubesResearch.GridDet
