import Dec27CRProfile

/-! Cubic convolutions for integer polynomial coefficient triples. -/

namespace ThreeCubesResearch.CubicReturn
open Polynomial

abbrev Block := ℕ × ℕ × ℕ

def degreeOf (a : Block) := a.1 + a.2.1 + a.2.2

def slice (s : Finset ℕ) (l : ℕ) := (s ×ˢ s ×ˢ s).filter fun a => degreeOf a=l

theorem slice_mem {s : Finset ℕ} {l : ℕ} {a : Block} :
    a ∈ slice s l ↔ (a.1∈s ∧ a.2.1∈s ∧ a.2.2∈s) ∧ degreeOf a=l := by
  simp [slice]

variable {R : Type*} [CommRing R]

def tri (v : ℕ → V R) (a : Block) :=
  v a.1 0 * v a.2.1 0 * v a.2.2 0 +
  v a.1 1 * v a.2.1 1 * v a.2.2 1 +
  v a.1 2 * v a.2.1 2 * v a.2.2 2

noncomputable def table (s : Finset ℕ) (v : ℕ → V R) : V (Polynomial R) :=
  fun k => ∑ i ∈ s, C (v i k)*X^i

theorem cubed (s : Finset ℕ) (v : ℕ → V R) (k : Fin 3) (l : ℕ) :
    ((table s v k)^3).coeff l =
    ∑ a ∈ slice s l, v a.1 k*v a.2.1 k*v a.2.2 k := by
  rw [slice,Finset.sum_filter]
  simp only [table,pow_succ,pow_zero,one_mul,Finset.sum_mul,Finset.mul_sum,
    finsetSum_coeff,Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun z _ => ?_
  dsimp [degreeOf]
  rw [show C (v z k)*X^z*(C (v j k)*X^j)*(C (v i k)*X^i) =
    C (v i k*v j k*v z k)* X^(i+j+z) by rw [map_mul,map_mul,pow_add,pow_add];ring]
  simp only [coeff_C_mul_X_pow,eq_comm]

theorem convolution (s : Finset ℕ) (v : ℕ → V R) (l : ℕ) :
    (form (table s v)).coeff l = ∑ a ∈ slice s l, tri v a := by
  simp only [form,coeff_add,cubed,tri,Finset.sum_add_distrib]

def sumval (b : ℕ → ℕ) (a : Block) := b a.1 + b a.2.1 + b a.2.2

def scaled (π : R) (b : ℕ → ℕ) (v : ℕ → V R) (i : ℕ) (k : Fin 3) :=
  π^(b i) * v i k

theorem exact_coeff {s : Finset ℕ} {v : ℕ → V R} {e : ℕ} {π r : R} {b : ℕ → ℕ}
    (h : form (table s (scaled π b v)) = C (π^e*r) * X^9) (l : ℕ) :
    (∑ a ∈ slice s l, π^(sumval b a)*tri v a) = if l=9 then π^e*r else 0 := by
  have h' := congrArg (fun P : R[X] => P.coeff l) h
  simp only [convolution,coeff_C_mul_X_pow] at h'
  refine Eq.trans ?_ h'
  apply Finset.sum_congr rfl
  intro a _
  simp only [tri,scaled,sumval,pow_add]
  ring

#print axioms exact_coeff
end ThreeCubesResearch.CubicReturn
