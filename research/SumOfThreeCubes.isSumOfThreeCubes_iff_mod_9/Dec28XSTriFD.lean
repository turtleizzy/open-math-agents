import Dec28XSWeights

/-! Forward differences of powers and a small positive-polynomial calculus. -/
namespace ThreeCubesResearch.XS.Tri

open Differences

theorem Dscale (k : ℕ) (b : ℤ) (f : ℕ → ℤ) (i : ℕ) :
    D k (fun j => b*f j) i=b*D k f i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [D_succ,D_succ k f,ih,ih]; ring

theorem Dsub (k : ℕ) (f g : ℕ → ℤ) (i : ℕ) :
    D k (fun j => f j-g j) i=D k f i-D k g i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [D_succ,D_succ k f,D_succ k g,ih,ih]; ring

theorem Dlinear (k : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    D (k+1) (fun j => (j:ℤ)*f j) i=
      (i:ℤ)*D (k+1) f i+(k+1:ℤ)*D k f (i+1) := by
  induction k generalizing i with
  | zero =>
    rw [D_succ,D_succ 0 f]
    simp only [D,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
    ring
  | succ k ih =>
    rw [D_succ,ih,ih,D_succ (k+1) f,D_succ k f (i+1)]
    push_cast
    ring

theorem Dpower (k : ℕ) (x : ℤ) (i : ℕ) :
    D k (fun j => (x*(j:ℤ))^k) i=(k.factorial:ℤ)*x^k := by
  induction k generalizing i with
  | zero => simp [D]
  | succ k ih =>
    have e : (fun j : ℕ => (x*(j:ℤ))^(k+1))=
        fun j : ℕ => x*((j:ℤ)*(x*(j:ℤ))^k) := by
      funext j
      rw [pow_succ']
      ring
    rw [e,Dscale,Dlinear k (fun j => (x*(j:ℤ))^k),D_succ k,ih,ih,Nat.factorial_succ,pow_succ]
    push_cast
    ring

inductive Positive : (ℤ → ℤ) → Prop where
  | constant (a : ℤ) (h : 0≤a) : Positive (fun _ => a)
  | variableX : Positive (fun x => x)
  | add {f g : ℤ → ℤ} (p : Positive f) (q : Positive g) : Positive (fun x => f x+g x)
  | mul {f g : ℤ → ℤ} (p : Positive f) (q : Positive g) : Positive (fun x => f x*g x)

namespace Positive

theorem zero_le {f : ℤ → ℤ} (p : Positive f) : 0≤f 0 := by
  induction p with
  | constant _ h => exact h
  | variableX => exact le_rfl
  | add _ _ i j => exact add_nonneg i j
  | mul _ _ i j => exact mul_nonneg i j

theorem monomial (k : ℕ) : Positive (fun x => x^k) := by
  induction k with
  | zero => simpa using constant 1 (by decide)
  | succ k ih => simpa only [pow_succ] using ih.mul variableX

theorem split {f : ℤ → ℤ} (p : Positive f) :
    ∃ g : ℤ → ℤ, Positive g ∧ ∀ x, f x=f 0+x*g x := by
  induction p with
  | constant a h => exact ⟨_,constant 0 le_rfl,fun x => by ring⟩
  | variableX => exact ⟨_,constant 1 (by decide),fun x => by ring⟩
  | add p q i j =>
    obtain ⟨g,u,e⟩ := i
    obtain ⟨h,v,d⟩ := j
    exact ⟨_,u.add v,fun x => by linear_combination e x+d x⟩
  | @mul a b p q i j =>
    obtain ⟨g,u,e⟩ := i
    obtain ⟨h,v,d⟩ := j
    exact ⟨_,(u.mul q).add ((constant _ p.zero_le).mul v),fun x => by
      linear_combination b x*(e x)+a 0*(d x)⟩

end Positive

#print axioms Dpower
#print axioms Positive.split
end ThreeCubesResearch.XS.Tri
