import Dec30LadderRoom

/-! Every recorded sample exceeds the height gap needed for the fixed graph. -/
namespace ThreeCubesResearch.Ladder

open Stride RootBarrier Switch

variable {p b E X : ℕ} {A W : Vec} {K C : ℤ} {d : Sample}

theorem Recorded.save (pb : 0< b) (h : Recorded A W E p b X d) (r : Room C p b E X)
    (_k : 0≤ K) (e : K≤ X) : K*sizeOut d< height d^2 := by
  have x : 1<(X:ℤ) := by have := r.two;omega
  have hx : 1≤(X:ℤ) := by omega
  obtain ⟨u,v⟩ := scales pb
  have de : depth b=side b+1+(2*m b-2) := by unfold depth side;omega
  have se : cap b+side b+2<(2*m b-2)*2 := by unfold cap side;omega
  have low : (X:ℤ)^(2*m b-2)≤ height d := by
    apply le_of_mul_le_mul_left _ (by positivity : 0<(X:ℤ)^(side b+1))
    rw [←pow_add,←de]
    apply h.low.trans
    rw [pow_succ]
    have := height_nn d
    nlinarith [mul_le_mul_of_nonneg_right (by omega : (2:ℤ)≤ X)
      (show 0≤ height d*(X:ℤ)^(side b) by positivity)]
  have high : sizeOut d≤(X:ℤ)^(cap b+side b+1) := by
    apply max_le
    · apply h.kb.trans
      exact pow_le_pow_right₀ hx (by unfold side;omega)
    · rw [abs_of_pos h.gp]
      apply (mul_le_mul h.gb h.high (height_nn d) (by positivity)).trans
      rw [mul_mul_mul_comm,←pow_add,pow_succ']
      exact mul_le_mul_of_nonneg_right r.extra (by positivity)
  calc
    _ ≤ (X:ℤ)*(X:ℤ)^(cap b+side b+1) := mul_le_mul e high (sizeOut_nn _) (by positivity)
    _ = (X:ℤ)^(cap b+side b+2) := by rw [←pow_succ']
    _ < (X:ℤ)^((2*m b-2)*2) := pow_lt_pow_right₀ x se
    _ ≤ height d^2 := by rw [pow_mul];exact pow_le_pow_left₀ (by positivity) low 2

#print axioms Recorded.save

end ThreeCubesResearch.Ladder
