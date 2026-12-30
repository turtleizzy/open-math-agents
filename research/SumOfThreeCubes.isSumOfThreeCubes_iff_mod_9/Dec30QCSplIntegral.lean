import Dec30QCSplIndex
import Dec30QCSftBase
import Mathlib.Algebra.Squarefree.Basic

/-! At squarefree index all integer planes are substitutions in the local family. -/
namespace ThreeCubesResearch.QC

namespace Spl

variable {a b c d r u v l q : ℤ}

namespace Row

variable {P Q V W : Row}

variable {k : ℤ}

def Whole (P Q : Row) (k : ℤ) : Prop :=
  (P.A=k*P.T ∧ Q.A=k*Q.T) ∨ (P.B=k*P.T ∧ Q.B=k*Q.T)

theorem Whole.full (h : Whole P Q k) : Full P Q 2 := by
  apply Coeff.full
  refine ⟨rfl,?_⟩
  rcases h with ⟨p,q⟩|⟨p,q⟩
  · exact Or.inl ⟨k*P.B,k*Q.B,by rw [p]; ring,by rw [p]; ring,by rw [q]; ring,by rw [q]; ring⟩
  · exact Or.inr ⟨k*P.A,k*Q.A,by rw [p]; ring,by rw [p]; ring,by rw [q]; ring,by rw [q]; ring⟩

theorem whole_iff (hd : Squarefree (P.S*Q.x-Q.S*P.x)) :
    Full P Q l ↔ l=2 ∧ ∃ k, Whole P Q k := by
  have nz₀ : nz P Q := by
    intro h
    rw [h] at hd
    exact not_isUnit_zero (hd 0 (dvd_zero _))
  constructor
  · intro h
    obtain ⟨e,i,j,m,n,g,v⟩ := h.slopes_of nz₀
    have d := Int.isUnit_iff.mp (hd j (by rwa [←pow_two]))
    refine ⟨e,i*j,?_⟩
    rcases v with v|v
    · left
      rw [v.first,v.second,v.one,v.two]
      rcases d with rfl|rfl <;> constructor <;> ring
    · right
      rw [v.first,v.second,v.one,v.two]
      rcases d with rfl|rfl <;> constructor <;> ring
  rintro ⟨rfl,k,h⟩
  exact h.full

theorem cube (e : P.A=k*P.T ∨ P.B=k*P.T) :
    P.x^3+P.y^3+P.z^3=Sft.G k P.T P.S := by
  rw [Sft.formula]
  have h : P.T-2*P.S=P.x := by unfold T; ring
  rw [h]
  rcases e with e|e
  · have a : (k-1)*P.T+2*P.S=P.y := by unfold A at e; linear_combination -e-h
    have b : (1-k)*P.T-P.S=P.z := by unfold S at a ⊢; linear_combination -a
    rw [a,b]
  · have a : (k-1)*P.T+2*P.S=P.z := by unfold B at e; linear_combination -e-h
    have b : (1-k)*P.T-P.S=P.y := by unfold S at a ⊢; linear_combination -a
    rw [a,b]
    ring

theorem Whole.substitute (h : Whole P Q k) (u v : ℤ) :
    let R := lin P Q u v
    R.x^3+R.y^3+R.z^3=Sft.G k R.T R.S := by
  apply cube
  rw [show (lin P Q u v).T=P.T*u+Q.T*v by simp [T,S,lin]; ring,
    show (lin P Q u v).A=P.A*u+Q.A*v by simp [A,lin]; ring,
    show (lin P Q u v).B=P.B*u+Q.B*v by simp [B,lin]; ring]
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl (by rw [a,b]; ring)
  · exact Or.inr (by rw [a,b]; ring)

#print axioms whole_iff
#print axioms Whole.substitute

end Row
end Spl

end ThreeCubesResearch.QC
