import Dec30QCSolidPrime
import Mathlib.Algebra.Polynomial.Roots

/-! An integer polynomial along an affine line, tracking a chosen coefficient and a degree bound. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

open Polynomial

def Along (d : ℕ) (f : ℤ → ℤ) (a : ℤ) : Prop :=
  ∃ P : Polynomial ℤ, P.natDegree ≤ d ∧ P.coeff d=a ∧ ∀ t, P.eval t=f t

namespace Along
variable {d e : ℕ} {f g : ℤ → ℤ} {a b : ℤ}

theorem const (a : ℤ) : Along 0 (fun _ => a) a :=
  ⟨Polynomial.C a,by simp,by simp,by simp⟩

theorem line (a b : ℤ) : Along 1 (fun t => a+t*b) b :=
  ⟨Polynomial.C a+Polynomial.X*Polynomial.C b,
    natDegree_add_le_of_degree_le (by simp)
      (natDegree_mul_le.trans (by simp)),by rw [coeff_add,coeff_C]; simp,by simp⟩

theorem add (h : Along d f a) (k : Along d g b) :
    Along d (fun t => f t+g t) (a+b) := by
  obtain ⟨P,hp,rfl,hf⟩ := h
  obtain ⟨Q,hq,rfl,hg⟩ := k
  exact ⟨P+Q,natDegree_add_le_of_degree_le hp hq,coeff_add ..,by simp [hf,hg]⟩

theorem sub (h : Along d f a) (k : Along d g b) :
    Along d (fun t => f t-g t) (a-b) := by
  obtain ⟨P,hp,rfl,hf⟩ := h
  obtain ⟨Q,hq,rfl,hg⟩ := k
  exact ⟨P-Q,(natDegree_sub_le ..).trans (max_le hp hq),coeff_sub ..,by simp [hf,hg]⟩

theorem mul (h : Along d f a) (k : Along e g b) :
    Along (d+e) (fun t => f t*g t) (a*b) := by
  obtain ⟨P,hp,rfl,hf⟩ := h
  obtain ⟨Q,hq,rfl,hg⟩ := k
  exact ⟨P*Q,natDegree_mul_le_of_le hp hq,coeff_mul_add_eq_of_natDegree_le hp hq,
    by simp [hf,hg]⟩

theorem pow (h : Along d f a) (m : ℕ) : Along (m*d) (fun t => f t^m) (a^m) := by
  obtain ⟨P,hp,rfl,hf⟩ := h
  exact ⟨P^m,natDegree_pow_le_of_le m hp,coeff_pow_of_natDegree_le hp,by simp [hf]⟩

theorem scale (h : Along d f a) (b : ℤ) :
    Along d (fun t => b*f t) (b*a) := by simpa using (const b).mul h

theorem padded (h : Along d f a) (hl : d < e) : Along e f 0 := by
  obtain ⟨P,hp,_,hf⟩ := h
  exact ⟨P,hp.trans hl.le,coeff_eq_zero_of_natDegree_lt (hp.trans_lt hl),hf⟩

end Along

#print axioms Along.line
#print axioms Along.pow

end Flag.Solid

end ThreeCubesResearch.QC
