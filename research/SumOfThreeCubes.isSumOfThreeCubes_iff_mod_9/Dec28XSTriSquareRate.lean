import Dec28XSTriCoefficient

/-! A single constant for the asymptotic four-thirds construction.
At surplus 3m²+1 there is a row from depth 4m²+O_n(m+1). -/
namespace ThreeCubesResearch.XS.Tri

theorem bounded_loss (k : ℕ) {K l : ℤ} (p : 0≤K) {c : ℕ} (u : 0<c)
    (h : loss 2 K l<3^c) : loss (k+2) K l<3^((k+1)*c) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have f : loss (k+1+2) K l≤3*loss (k+2) K l := by
      have d : 0≤2^(k+2)*(K+4+4*|l|)*((k:ℤ)+2) := by positivity
      unfold loss
      rw [pow_succ _ (k+2)]
      push_cast
      linarith only [d]
    have g := mul_lt_mul_of_pos_left ih (by decide : (0:ℤ)<3)
    apply f.trans_lt
    apply g.trans_le
    rw [←pow_succ']
    exact pow_le_pow_right₀ (by decide) (by rw [Nat.succ_mul (k+1)]; omega)

def SquareRate (n : ℤ) : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, Strong n (4*k^2+C*(k+1)) (3*k^2+1)

theorem SquareRate.neg {n : ℤ} (p : SquareRate n) : SquareRate (-n) := by
  obtain ⟨C,c⟩ := p
  exact ⟨C,fun k => (c k).neg⟩

theorem triple_square {n : ℤ} (h : 9∣n-3) : SquareRate n := by
  obtain ⟨t,e,s⟩ := get_seed (n:=n) (a:=2) (r:=1)
    (by omega) (by decide) (by decide) (by norm_num; omega)
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (loss 2 (allowance 2 t) (2*t^2))
    (by decide : (1:ℤ)<3)
  let c := b+1
  have hc := hb.trans_le (pow_le_pow_right₀ (by decide) (show b≤c by omega))
  refine ⟨8*(c+e+4),?_⟩
  intro k
  obtain ⟨w⟩ := taylor (k+2) (by omega)
  obtain ⟨d,u,base,unit⟩ := order_three w.nz
  have small := w.order_bound (d:=d) (by omega) ⟨u,base⟩
  let M := k+c+e+3
  have pm := Nat.le_mul_of_pos_left M (show 0<k+1 by omega)
  obtain ⟨x,y,p⟩ := s.solve (D:=2*((k+1)*M)) (N:=n)
    (by dsimp [M] at pm ⊢; omega) (by rw [sub_self]; exact dvd_zero _)
  have g := high_pair_margin w base unit p (by dsimp [M]; omega : c+d+1≤M)
    (bounded_loss k (by have := allowance_pos 2 t; omega) (by omega) hc)
  refine g.weaken ?_ ?_
  · unfold M
    nlinarith
  · unfold M
    nlinarith

theorem square_rate (n : ℤ) : Admissible n ↔ SquareRate n := by
  constructor
  · intro h
    unfold Admissible Int.ModEq at h
    by_cases p : 9∣n-3
    · exact triple_square p
    by_cases q : 9∣-n-3
    · simpa using (triple_square q).neg
    obtain ⟨C,c⟩ := near_start (n:=n) (by omega)
    exact ⟨C,fun k => (c (3*k^2)).weaken (by nlinarith) le_rfl⟩
  · rintro ⟨C,c⟩
    obtain ⟨x,y,z,g⟩ := c 1
    exact admissible_of_level ((pow_dvd_pow (3:ℤ) (by omega : 2≤4+2*C+(3*1^2+1))).trans
      (g (4+2*C) (by norm_num; omega)))

#print axioms bounded_loss
#print axioms triple_square
#print axioms square_rate
end ThreeCubesResearch.XS.Tri
