import Dec30QCJetCycle
import Mathlib.Algebra.Polynomial.Derivative

/-! The coefficient test on three equal-size successive blocks of a cyclic lattice. -/
namespace ThreeCubesResearch.QC

namespace Jet

open Matrix Polynomial

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
def shift : Matrix (ι ⊕ ι ⊕ ι) (ι ⊕ ι ⊕ ι) R :=
  block 0 0 1 1 0 0 0 1 0

omit [Fintype ι] [DecidableEq ι] [CommRing R] in
theorem write_block (T : Matrix (ι ⊕ ι ⊕ ι) (ι ⊕ ι ⊕ ι) R) :
    ∃ A B C D E F G H I, T = block A B C D E F G H I := by
  let i : ι → ι ⊕ ι ⊕ ι := Sum.inl
  let j : ι → ι ⊕ ι ⊕ ι := fun x => Sum.inr (Sum.inl x)
  let k : ι → ι ⊕ ι ⊕ ι := fun x => Sum.inr (Sum.inr x)
  exact ⟨T.submatrix i i,T.submatrix i j,T.submatrix i k,
    T.submatrix j i,T.submatrix j j,T.submatrix j k,
    T.submatrix k i,T.submatrix k j,T.submatrix k k,by
      ext x y
      rcases x with x|x|x <;> rcases y with y|y|y <;> rfl⟩

theorem cyclic (h₃ : (3:R)=0)
    (T : Matrix (ι ⊕ ι ⊕ ι) (ι ⊕ ι ⊕ ι) R) (hc : T * shift = shift * T) :
    ∃ P : R[X], T.charpoly = P^3 := by
  obtain ⟨A,B,C,D,E,F,G,H,I,rfl⟩ := write_block T
  simp only [shift,block_mul,mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero] at hc
  have hG : G = B := by
    ext i j
    exact congrArg (fun M => M (Sum.inl i) (Sum.inl j)) hc.symm
  have hH : H = C := by
    ext i j
    exact congrArg (fun M => M (Sum.inl i) (Sum.inr (Sum.inl j))) hc.symm
  have hI : I = A := by
    ext i j
    exact congrArg (fun M => M (Sum.inl i) (Sum.inr (Sum.inr j))) hc.symm
  have hE : E = A := by
    ext i j
    exact congrArg (fun M => M (Sum.inr (Sum.inl i)) (Sum.inl j)) hc
  have hF : F = B := by
    ext i j
    exact congrArg (fun M => M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j))) hc
  have hD : D = C := by
    ext i j
    exact congrArg (fun M => M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j))) hc
  rw [hD,hE,hF,hG,hH,hI]
  exact ⟨_,cycle_charpoly h₃ A B C⟩

theorem cyclic_coeff (h₃ : (3:R)=0)
    (T : Matrix (ι ⊕ ι ⊕ ι) (ι ⊕ ι ⊕ ι) R) (hc : T * shift = shift * T)
    {i : ℕ} (hi : ¬ 3 ∣ i) : T.charpoly.coeff i = 0 := by
  obtain ⟨P,hP⟩ := cyclic h₃ T hc
  have hd : derivative T.charpoly = 0 := by
    rw [hP,derivative_pow,show ((3:ℕ):R)=0 by simpa using h₃,map_zero,zero_mul,zero_mul]
  obtain _|i := i
  · exact (hi (dvd_zero _)).elim
  have h := congrArg (fun p : R[X] => p.coeff i) hd
  simp only [coeff_derivative,← Nat.cast_succ,coeff_zero] at h
  have hs : i+1=3*((i+1)/3)+1 ∨ i+1=3*((i+1)/3)+2 := by omega
  let k : ℕ := (i+1)/3
  rcases hs with h1|h2
  · have hv : ((i+1:ℕ):R)=1 := by
      rw [h1]
      push_cast
      rw [h₃,zero_mul,zero_add]
    simpa [hv] using h
  have hv : ((i+1:ℕ):R)= -1 := by
    rw [h2]
    push_cast
    linear_combination ((↑k:R)+1)*h₃
  simpa [hv] using h

#print axioms cyclic
#print axioms cyclic_coeff

end Jet

end ThreeCubesResearch.QC
