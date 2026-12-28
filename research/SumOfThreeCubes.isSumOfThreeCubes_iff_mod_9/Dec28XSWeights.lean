import Dec28XSArithmetic

/-!
A binary expansion of the discrete product rule, keeping just enough
parity information for the leading term of square-root differences.
-/
namespace ThreeCubesResearch.XS
namespace Differences

def shift (f : ℕ → ℤ) : ℕ → ℤ := fun i => f (i+1)
def diff (f : ℕ → ℤ) : ℕ → ℤ := fun i => f (i+1) - f i
def D : ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  | 0, f => f
  | k+1, f => D k (diff f)

theorem D_succ (k : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    D (k+1) f i = D k f (i+1) - D k f i := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => exact ih (diff f)

theorem D_shift (k : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    D k (shift f) i = D k f (i+1) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => exact ih (diff f)

theorem D_sum (k : ℕ) (f g : ℕ → ℤ) (i : ℕ) :
    D k (fun t => f t + g t) i = D k f i + D k g i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [D_succ, D_succ k f, D_succ k g, ih, ih]; ring

theorem D_product (k : ℕ) (f g : ℕ → ℤ) (i : ℕ) :
    D (k+1) (fun t => f t*g t) i =
      D k (fun t => diff f t * shift g t) i + D k (fun t => f t * diff g t) i := by
  rw [D, show diff (fun t => f t*g t) = fun t => diff f t * shift g t + f t * diff g t by
    ext t
    simp only [diff, shift]
    ring, D_sum]

def Weight (e : Prop) (a x : ℤ) : Prop := ∃ u : ℤ, x = a*u ∧ (e → u%2=1)
abbrev Sharp (a x : ℤ) := Weight True a x

variable {a b x y q : ℤ} {e : Prop}

theorem Weight.dvd (h : Weight e a x) : a ∣ x := by
  obtain ⟨u,hu,_⟩ := h
  exact ⟨u,hu⟩

theorem Weight.mul (hx : Weight e a x) (hy : Weight e b y) : Weight e (a*b) (x*y) := by
  obtain ⟨u,rfl,hu⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  refine ⟨u*v,by ring,?_⟩
  intro he
  rw [Int.mul_emod,hu he,hv he]
  decide

theorem Weight.add_two (hx : Weight e a x) (hy : Weight e a y)
    {z : ℤ} (hz : Weight e a z) : Weight e a (x+(y+z)) := by
  obtain ⟨u,rfl,hu⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  obtain ⟨w,rfl,hw⟩ := hz
  refine ⟨u+(v+w),by ring,?_⟩
  intro he
  specialize hu he
  specialize hv he
  specialize hw he
  omega

/-- If all terms have the expected lower bound, so does the remainder.
If all are sharp, so is the remainder, since there are 2^k-1 summands. -/
theorem remainder (k : ℕ) (hk : 0 < k) (f g : ℕ → ℤ)
    (hf : ∀ j < k, ∀ i, Weight e (a*q^j) (D j f i))
    (hg : ∀ j ≤ k, ∀ i, Weight e (b*q^j) (D j g i)) (i : ℕ) :
    Weight e (a*b*q^k) (D k (fun t => f t*g t) i - D k f i * g (i+k)) := by
  induction k generalizing a b f g with
  | zero => omega
  | succ k ih =>
    rw [D_product]
    by_cases h : k=0
    · subst k
      simp only [D,shift,add_sub_cancel_left]
      have r := (hf 0 (by omega) i).mul (hg 1 le_rfl i)
      simpa only [zero_add,pow_zero,mul_one,pow_one,←mul_assoc,D] using r
    have r := ih (a:=a*q) (b:=b) (by omega) (diff f) (shift g)
      (by
        intro j hj t
        rw [mul_assoc,←pow_succ']
        exact hf (j+1) (by omega) t)
      (by
        intro j hj t
        rw [D_shift]
        exact hg _ (by omega) _)
    have s := ih (a:=a) (b:=b*q) (by omega) f (diff g)
      (by
        intro j hj t
        exact hf _ (by omega) _)
      (by
        intro j hj t
        rw [mul_assoc,←pow_succ']
        exact hg (j+1) (by omega) t)
    have p := (hf k (by omega) i).mul (hg 1 (by omega) (i+k))
    rw [show a*q*b*q^k=a*b*q^(k+1) by ring] at r
    rw [show a*(b*q)*q^k=a*b*q^(k+1) by ring] at s
    rw [show a*q^k*(b*q^1)=a*b*q^(k+1) by ring] at p
    convert r.add_two s p using 1
    change _ + _ - D k (diff f) i * g (i+k+1) = _
    simp only [shift,show D 1 g = diff g from rfl]
    ring

theorem bound (k : ℕ) (f : ℕ → ℤ) {B : ℤ} (h : ∀ i ≤ k, |f i| < B) :
    |D k f 0| < (2:ℤ)^k * B := by
  induction k generalizing f B with
  | zero => simpa [D] using h 0 le_rfl
  | succ k ih =>
    rw [D,pow_succ,mul_assoc]
    apply ih
    intro i hi
    exact (abs_sub _ _).trans_lt (by linarith [h i (by omega),h (i+1) (by omega)])

#print axioms remainder
#print axioms bound
end Differences
end ThreeCubesResearch.XS
