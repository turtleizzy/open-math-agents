import Dec30LadderRecord

/-! A single fixed threshold absorbs constants from two consecutive scales. -/
namespace ThreeCubesResearch.Ladder

open Stride RootBarrier Switch

variable {p b E X Y i : ℕ} {A W : Vec} {K C Z L R : ℤ} {d : Sample}

structure Room (C : ℤ) (p b E X : ℕ) : Prop where
  two : 2≤ X
  fac : (order b+1+order b).factorial< X
  extra : (E:ℤ)*width (order b) p≤ X
  pos : (|C| +1)*width (order b) p*(p:ℤ)^(side b)≤ X
  g : (E:ℤ)*(p:ℤ)^(cap b)≤ X
  k : |C| *(p:ℤ)^(cap b+2*m b)≤ X

theorem room_late (C : ℤ) (p b E : ℕ) : ∃ N : ℕ, ∀ X : ℕ, N≤ X → Room C p b E X := by
  refine ⟨2+(order b+1+order b).factorial+((E:ℤ)*width (order b) p).toNat+
    ((|C| +1)*width (order b) p*(p:ℤ)^(side b)).toNat+
    ((E:ℤ)*(p:ℤ)^(cap b)).toNat+(|C| *(p:ℤ)^(cap b+2*m b)).toNat,
    fun X h => ?_⟩
  constructor <;> omega

theorem pad (yp : Y≤ X*p) (cp : 0≤ C) (a : Z≤ C*(Y:ℤ)^i)
    (c : C*(p:ℤ)^i≤ X) : Z≤(X:ℤ)^(i+1) := by
  apply a.trans
  have y : (Y:ℤ)≤(X:ℤ)*p := by exact_mod_cast yp
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) y i) cp).trans
  rw [mul_pow,mul_left_comm,pow_succ]
  exact mul_le_mul_of_nonneg_left c (by positivity)

theorem Recorded.within (h : Recorded A W E p b Y d) (r : Room C p b E X)
    (y : Y≤ X*p) : Small b X (scaled C d) := by
  have a := width_pos (order b) p
  have x := r.two
  have w := height_nn d
  have v : (|C| +1)*height d≤(X:ℤ)^(side b+1) := by
    apply pad y (show 0≤(|C| +1)*width (order b) p by positivity) _ r.pos
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h.high (by positivity)
  have u : |C| *|d.k|≤(X:ℤ)^(cap b+2*m b+1) :=
    pad y (abs_nonneg C) (mul_le_mul_of_nonneg_left h.kb (abs_nonneg C)) r.k
  constructor
  · exact (le_max_left _ _).trans ((le_mul_of_one_le_left w (by simp)).trans v)
  · rw [scaled,abs_mul]
    exact (mul_le_mul (by omega : |C|≤ |C| +1) (le_max_right _ _) (abs_nonneg _) (by positivity)).trans v
  · rw [scaled,abs_of_pos h.gp]
    exact (pad y (by positivity) h.gb r.g).trans (pow_le_pow_right₀ (by omega) (by omega))
  · rw [scaled,abs_mul]
    exact u.trans (pow_le_pow_right₀ (by omega) (by omega))

#print axioms Recorded.within

end ThreeCubesResearch.Ladder
