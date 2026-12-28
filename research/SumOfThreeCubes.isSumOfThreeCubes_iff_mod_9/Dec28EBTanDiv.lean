import Dec28EBTanAlg
import Mathlib.RingTheory.Ideal.Basic

/-! The scalar annihilator of a residue in a principal quotient of a cubic order. -/
namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra

variable {R : Type*} [CommRing R]

def axes (x : R) : Vec R := ⟨x,0,0⟩
def Divides (n : R) (X U : Vec R) := ∃ T, mul n X T = U

variable {n : R} {X Y U V : Vec R}

theorem mul_axes (n a : R) (X : Vec R) : mul n X (axes a)=sc a X := by
  apply Vec.ext <;> simp only [mul,axes,sc] <;> ring

theorem adj_pair (n : R) (X : Vec R) : mul n X (adj n X) = axes (N n X) := by
  apply Vec.ext <;> simp only [axes,mul,adj,N] <;> ring

theorem prod_sc (n a : R) (X Y : Vec R) :
    mul n X (sc a Y)=sc a (mul n X Y) := by
  rw [NormGrid.mul_comm,mul_sc,NormGrid.mul_comm n Y]

theorem Divides.prod (j : Divides n X U) (Y : Vec R) : Divides n X (mul n U Y) := by
  obtain ⟨T,rfl⟩ := j
  exact ⟨mul n T Y,(prod_assoc ..).symm⟩

theorem Divides.add (j : Divides n X U) (k : Divides n X V) : Divides n X (plus U V) := by
  obtain ⟨T,rfl⟩ := j
  obtain ⟨W,rfl⟩ := k
  exact ⟨plus T W,prod_plus ..⟩

theorem Divides.sub (j : Divides n X U) (k : Divides n X V) : Divides n X (diff U V) := by
  obtain ⟨T,rfl⟩ := j
  obtain ⟨W,rfl⟩ := k
  exact ⟨diff T W,prod_diff ..⟩

def annihilator (n : R) (X U : Vec R) : Ideal R where
  carrier := {a | Divides n X (sc a U)}
  zero_mem' := by
    exact ⟨axes 0,by apply Vec.ext <;> simp [mul,axes,sc]⟩
  add_mem' := by
    intro a b h j
    change Divides n X (sc a U) at h
    change Divides n X (sc b U) at j
    change Divides n X (sc (a+b) U)
    rw [show sc (a+b) U=plus (sc a U) (sc b U) by apply Vec.ext <;> simp [sc,plus,add_mul]]
    exact h.add j
  smul_mem' := by
    rintro a b ⟨T,t⟩
    exact ⟨sc a T,by rw [prod_sc,t,double_sc];rfl⟩

theorem norm_mem (n : R) (X U : Vec R) : N n X ∈ annihilator n X U :=
  ⟨_,prod_adj n X U⟩

theorem other_mem (h : Divides n X (mul n U (adj n Y))) : N n Y ∈ annihilator n X U := by
  change Divides n X (sc (N n Y) U)
  rw [←adj_cancel]
  exact h.prod _

theorem sharp_mem (h : Divides n X (mul n U (adj n Y))) :
    Divides n X (mul n U (adj n (mul n X Y))) := by
  rw [adj_prod,NormGrid.mul_comm n (adj n X),←prod_assoc]
  exact h.prod _

#print axioms norm_mem
#print axioms sharp_mem

end ThreeCubesResearch.FixedGrid
