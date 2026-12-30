import Dec29SwitchHeight

/-! The inhomogeneous alternative of Dirichlet approximation is incompatible with the height constraint. -/
namespace ThreeCubesResearch.Switch

open Stride RootBarrier Block

variable {A W : Vec} {X E : ℕ} {K C m j z : ℤ}

structure Enough (E : ℕ) (K C : ℤ) : Prop where
  c : 1≤ C
  lo : 3≤ K
  high : (1+2*(E:ℤ))*C≤ K

theorem large (f : Avoid A W E X K) (t : Enough E K C) (e : 0< E) (x : 0< X)
    (nz : m≠0 ∨ j≠0) (h : Mark A W (X^592510) m j z)
    (l : |m|≤ C*(X:ℤ)^296255) (u : |j|≤ C*(X:ℤ)^296255)
    {r k : ℤ} (lo : (X:ℤ)^174990≤ r) (hi : r≤2*(X:ℤ)^174990)
    (d : (X:ℤ)^592510∣k-(1+E*r)*z) (s : (X:ℤ)^121265*|k|≤3*(X:ℤ)^592510) :
    False := by
  have xp : 0<(X:ℤ) := by positivity
  obtain ⟨a,b⟩ := step_height xp (by positivity : 0<(E:ℤ)) lo hi
  have gp := (pow_pos xp _).trans_le a
  have rp := (pow_pos xp _).trans_le lo
  have cast : (↑(1+E*r.toNat : ℕ):ℤ)=1+E*r := by push_cast;rw [Int.toNat_of_nonneg rp.le]
  have gl : X^174990≤1+E*r.toNat := by rw [←cast] at a;exact_mod_cast a
  refine f nz h (u:=471245) (by decide) (by decide) (step_coprime _ _) gl
    (dvd_of_eq cast) gp d (times_scale xp b l gp.le t.high)
    (times_scale xp b u gp.le t.high) ?_
  exact (cancel_scale (a:=121265) (b:=471245) xp s).trans
    (mul_le_mul_of_nonneg_right t.lo (by positivity))

#print axioms large

end ThreeCubesResearch.Switch
