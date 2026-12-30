import Dec30NXLattice
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! The exact index at every primitive active flag, including primes shared by determinant factors. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual QuadraticAlgebra

set_option maxHeartbeats 2000000

abbrev Pair := Fin 2 → ℤ

def packet (a b : Eis) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![a.re,b.re;a.im,b.im]

def coords (p : Eis) : Pair := ![p.re,p.im]

def basisLattice (a b : Eis) : Submodule ℤ Pair :=
  LinearMap.range (packet a b).toLin'

theorem packet_det (a b : Eis) : (packet a b).det=wedge a b := by
  simp [packet,Matrix.det_fin_two,wedge]
  ring

theorem packet_apply (a b : Eis) (x : Pair) :
    (packet a b).toLin' x = coords (x 0*a+x 1*b) := by
  funext i
  rw [Matrix.toLin'_apply]
  fin_cases i <;>
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,packet,coords,re_mul,im_mul] <;> ring

theorem packet_rule (a b p : Eis) :
    coords p ∈ basisLattice a b ↔ ∃ i j : ℤ, p=i*a+j*b := by
  constructor
  · rintro ⟨x,h⟩
    rw [packet_apply] at h
    exact ⟨x 0,x 1,QuadraticAlgebra.ext (congrFun h.symm 0) (congrFun h.symm 1)⟩
  · rintro ⟨i,j,rfl⟩
    exact ⟨![i,j],packet_apply _ _ _⟩

theorem index_packet {a b : Eis} (h : wedge a b≠0) :
    Nat.card (Pair ⧸ basisLattice a b) = (wedge a b).natAbs := by
  have hd : (packet a b).det≠0 := by rwa [packet_det]
  have hi : Function.Injective (packet a b).toLin' :=
    Matrix.mulVec_injective_of_det_ne_zero hd
  let e := LinearEquiv.ofInjective (packet a b).toLin' hi
  rw [←(basisLattice a b).natAbs_det_equiv e]
  change (LinearMap.det (packet a b).toLin').natAbs=_
  rw [LinearMap.det_toLin',packet_det]

theorem index {v : Vec Eis} (hv : zeroLine v) (hp : Primitive v)
    (hd : denominator v≠0) :
    ∃ L : Submodule ℤ Pair,
       (∀ p : Eis, coords p ∈ L ↔ Divides (denominator v) (triples v p)) ∧
       (content (normal v)).natAbs * Nat.card (Pair ⧸ L) = (denominator v).natAbs := by
  obtain ⟨u,w,z,hb⟩ := adapted_basis (normal_ne hv hp hd)
  obtain ⟨l,hl⟩ := hp
  obtain ⟨h,e⟩ := lattice hv hl hd hb
  have hn : wedge (coeff v l u) (coeff v l w)≠0 :=
    right_ne_zero_of_mul (by rw [h];exact neg_ne_zero.mpr hd)
  refine ⟨basisLattice (coeff v l u) (coeff v l w),fun p => ?_,?_⟩
  · rw [packet_rule,e]
  · rw [index_packet hn,←Int.natAbs_mul,h,Int.natAbs_neg]

#print axioms index_packet
#print axioms index

end ThreeCubesResearch.NX
