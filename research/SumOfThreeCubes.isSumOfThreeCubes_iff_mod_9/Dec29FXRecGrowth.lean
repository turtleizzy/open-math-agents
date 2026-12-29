import Dec29FXRecBack

/-! Quantitative growth for a chain ending at any two signs.
A fifth-power inequality suffices for the additive fourth-power
defect estimate in the formal statement. -/

namespace ThreeCubesResearch.FX.Rec

variable {n a b c d m : ℤ} {P Q : Point ℤ} {k : ℕ}

theorem growth_step (step : a*c=b^3-d) (h1 : 16 ≤ |b|)
    (h2 : |d| ≤ |b|+1) (h3 : 4*|c|^2 ≤ |b|) :
    |b|^5 ≤ |a|^2 ∧ 4*|b|^2 ≤ |a| ∧ |b| ≤ |a| := by
  have b0 := abs_nonneg b
  have p : 2*(|b|+1) ≤ |b|^3 := by
    nlinarith [mul_nonneg (show 0≤|b|-16 by omega) (sq_nonneg |b|)]
  have z : |b|^3 ≤ 2*(|a| * |c|) := by
    have u := abs_add_le (a*c) d
    rw [show a*c+d=b^3 by rw [step];ring,abs_pow,abs_mul] at u
    omega
  have e : |b|^5 ≤ |a|^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < |b| by omega)
    calc
      _ = (|b|^3)^2 := by ring
      _ ≤ (2*(|a| * |c|))^2 := pow_le_pow_left₀ (by positivity) z _
      _ = |a|^2*(4*|c|^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have y : 4*|b|^2 ≤ |a| := by
    apply le_of_pow_le_pow_left₀ (show 2≠0 by decide) (abs_nonneg _)
    calc
      _ = 16*|b|^4 := by ring
      _ ≤ |b| * |b|^4 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = |b|^5 := by ring
      _ ≤ _ := e
  exact ⟨e,y,by nlinarith⟩

def Large (m : ℤ) (P : Point ℤ) : Prop :=
  m ≤ |P.x| ∧ 4*|P.y|^2 ≤ |P.x|

theorem of_signs {b : Coef ℤ} (h : b.On P) (x : |P.y|=1)
    (y : |(b.step P).y|=1) (size : 16 ≤ |b.c|-1) :
    Large (|b.c|-1) P := by
  have e := Coef.exchange h
  have q := abs_sub (P.y^3) (P.x*(b.step P).y)
  rw [show P.y^3-P.x*(b.step P).y=b.c by rw [e];ring,abs_pow,abs_mul,x,y] at q
  norm_num at q
  unfold Large
  rw [x]
  omega

theorem propagate {b : Coef ℤ} (h : b.On P) (n : 16 ≤ m)
    (z : |b.c| ≤ m+1) (next : Large m (b.step P)) :
    Large m P ∧ |P.y|^5 ≤ |P.x|^2 := by
  obtain ⟨v,w⟩ := next
  change m ≤ |P.y| at v
  obtain ⟨a,d,e⟩ := growth_step (Coef.exchange h) (by omega) (by omega) w
  exact ⟨⟨v.trans e,d⟩,a⟩

theorem lower_chain (hn : 1 < |n|) (h : Reaches n P (k+1) Q)
    (x : |Q.x|=1) (y : |Q.y|=1) (bound : 16 ≤ |(param n k).c|-1)
    {i : ℕ} (ik : i ≤ k) :
    Large (|(param n k).c|-1) (orbit n P i) := by
  let m := |(param n k).c|-1
  have endpt : Large m (orbit n P k) := by
    have e : |(orbit n P k).y|=1 := by rw [←h.endpt] at x; exact x
    exact of_signs (h.prim k (by omega)).on e (show |(orbit n P (k+1)).y|=1 by
      rw [h.endpt];exact y) bound
  suffices ∀ j : ℕ, Large m (orbit n P (k-j)) by
    simpa [Nat.sub_sub_self ik] using this (k-i)
  intro j
  induction j with
  | zero => simpa using endpt
  | succ j ih =>
    by_cases w : j<k
    · have eq : k-j=k-(j+1)+1 := by omega
      rw [eq,orbit] at ih
      exact (propagate (h.prim _ (by omega)).on bound
        (by have := param_mono hn (show k-(j+1) ≤ k by omega);omega) ih).1
    · simpa [show k-(j+1)=0 by omega,show k-j=0 by omega] using ih

theorem lower_first (hn : 1 < |n|) (h : Reaches n P (k+1) Q)
    (x : |Q.x|=1) (y : |Q.y|=1) (bound : 16 ≤ |(param n k).c|-1)
    (kp : 1≤k) :
    |(param n k).c|-1 ≤ |P.y| ∧ |P.y|^5 ≤ |P.x|^2 := by
  have v := lower_chain hn h x y bound kp
  exact ⟨v.1,(propagate (h.prim 0 (by omega)).on bound
    (by have := param_mono hn (show 0≤k by omega);omega) v).2⟩

#print axioms growth_step
#print axioms propagate
#print axioms lower_chain
#print axioms lower_first

end ThreeCubesResearch.FX.Rec
