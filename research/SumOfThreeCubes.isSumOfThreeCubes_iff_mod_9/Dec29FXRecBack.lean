import Dec29FXRecBase

/-! Starting with an arbitrary sign pair, reverse the exchanges through
any prescribed number of steps. -/

namespace ThreeCubesResearch.FX.Rec

def finish (b : Coef ℤ) (a d : ℤ) : Point ℤ :=
  ⟨a,d,(b.r*a^3+d^3-b.c)*a*d⟩

variable {n a d : ℤ} {k : ℕ} {Q : Point ℤ}

theorem finish_ok (b : Coef ℤ) (ha : |a|=1) (hd : |d|=1) :
    Primitive b (finish b a d) := by
  have a2 : a^2=1 := by rw [←sq_abs,ha,one_pow]
  have d2 : d^2=1 := by rw [←sq_abs,hd,one_pow]
  refine ⟨?_, ⟨0,a,?_⟩,⟨0,d,?_⟩⟩ <;> simp only [finish,Coef.On]
  · calc
      _ = (b.r*a^3+d^3-b.c)*(a^2*d^2) := by rw [a2,d2]; ring
      _ = _ := by ring
  · linear_combination a2
  · linear_combination d2

structure Reaches (n : ℤ) (P : Point ℤ) (k : ℕ) (Q : Point ℤ) : Prop where
  endpt : orbit n P k=Q
  prim : ∀ i ≤ k, Primitive (param n i) (orbit n P i)

theorem reverse (hn : 1 < |n|) (h : Primitive (param n k) Q) :
    ∃ P, Reaches n P k Q := by
  induction k generalizing Q with
  | zero =>
    refine ⟨Q,rfl,fun i l => ?_⟩
    obtain rfl : i=0 := by omega
    exact h
  | succ k ih =>
    have c : 1 < |(param n k).next.c| := by
      change 1 < |(param n (k+1)).c|
      have e := (param_growth hn (k+1)).1.2
      omega
    obtain ⟨U,m,v⟩ := reverse_step (b:=param n k) c h
    obtain ⟨P,g⟩ := ih m
    have a : orbit n P (k+1)=Q := by rw [orbit,g.endpt,v]
    refine ⟨P,a,fun i l => ?_⟩
    rcases l.eq_or_lt with h'|h'
    · rw [h',a]
      exact h
    · exact g.prim i (by omega)

theorem from_signs (hn : 1 < |n|) (ha : |a|=1) (hd : |d|=1) (k : ℕ) :
    ∃ P, Reaches n P k (finish (param n k) a d) :=
  reverse hn (finish_ok _ ha hd)

#print axioms finish_ok
#print axioms reverse
#print axioms from_signs

end ThreeCubesResearch.FX.Rec
