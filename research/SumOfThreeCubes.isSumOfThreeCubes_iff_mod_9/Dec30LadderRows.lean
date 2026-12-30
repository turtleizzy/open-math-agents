import Dec30LadderScale

/-! Translation of the two homogeneous blocks by an integral matrix. -/
namespace ThreeCubesResearch.Ladder

open Matrix Finset

structure Sample where
  x : ℤ
  y : ℤ
  g : ℤ
  k : ℤ

abbrev Index (t : ℕ) := Fin (t+1) ⊕ Fin t

def term (c x y : ℤ) (t i : ℕ) := c*x^(t-i)*y^i

def row (t : ℕ) (d : Sample) : Index t → ℤ
  | .inl i => term d.g d.x d.y t i
  | .inr i => term d.k d.x d.y (t-1) i

def shift (r : ℤ) (i j : ℕ) := r^(j-i)*(j.choose i : ℤ)

theorem binomial (c x y r : ℤ) {j t n : ℕ} (a : j≤ t) (b : j< n) :
    ∑ i : Fin n, term c x y t i * shift r i j = term c x (y+r*x) t j := by
  let f (i : ℕ) := term c x y t i * shift r i j
  have h : ∑ i ∈ range (j+1), f i = ∑ i ∈ range n, f i := by
    apply sum_subset (range_mono b)
    intro i _ hi
    have lt : j< i := by simp only [mem_range] at hi;omega
    simp [f,shift,Nat.choose_eq_zero_of_lt lt]
  change ∑ i : Fin n, f i = _
  rw [Fin.sum_univ_eq_sum_range f,←h,term,add_pow,mul_sum]
  apply sum_congr rfl
  intro i hi
  have l := mem_range.mp hi
  unfold f term shift
  rw [mul_pow,show t-i=t-j+(j-i) by omega,pow_add]
  ring

def translate (t : ℕ) (r s : ℤ) : Matrix (Index t) (Index t) ℤ :=
  .of (fun a b => match a,b with
    | .inl i,.inl j => shift r i j
    | .inl i,.inr j => s*shift r i j
    | .inr _,.inl _ => 0
    | .inr i,.inr j => shift r i j)

def off (r s : ℤ) (d : Sample) : Sample :=
  ⟨d.x,d.y-r*d.x,d.g,d.k-d.g*(s*d.x)⟩

theorem translate_rows {t : ℕ} (r s : ℤ) (d : Index t → Sample) :
    of (fun i => row t (d i)) =
      of (fun i => row t (off r s (d i))) * translate t r s := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  cases j with
  | inl j =>
    simp only [Matrix.of_apply,translate,row,off,mul_zero,sum_const_zero,add_zero]
    rw [binomial _ _ _ _ (by omega) j.isLt,sub_add_cancel]
  | inr j =>
    simp only [Matrix.of_apply,translate,row,off,show ∀ a u : ℤ, a*(s*u)=s*(a*u)
      from fun _ _ => by ring,←mul_sum]
    rw [binomial _ _ _ _ (by omega) (by omega),binomial _ _ _ _ (by omega) j.isLt,
      sub_add_cancel]
    unfold term
    rw [show t-j.val=(t-1-j.val)+1 by omega,pow_succ]
    ring

#print axioms translate_rows

end ThreeCubesResearch.Ladder
