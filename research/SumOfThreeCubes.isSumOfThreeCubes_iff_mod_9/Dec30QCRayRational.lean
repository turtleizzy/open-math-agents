import Dec30QCRaySelect
import Dec30QCKitGlobal

/-! Rational starting points whose denominator primes satisfy the hypotheses of the sextic test. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

variable {n c D : ℤ} {M p : ℕ} {A : Vec}

def mark (A : Vec) := A 0+A 1
noncomputable def wall (A : Vec) := barrier (A 0) (A 1) (A 2)

structure Initial (n c : ℤ) (M : ℕ) (D : ℤ) (A : Vec) : Prop where
  size : 1 < D.natAbs
  cp : IsCoprime (M:ℤ) D
  level : cube A=n*D^3
  good : ∀ p ∈ D.natAbs.primeFactors, 18 < p ∧ (M:ZMod p) ≠ 0 ∧ (n:ZMod p) ≠ 0 ∧
    (c:ZMod p) ≠ 0 ∧ ∀ i, (A i:ZMod p) ≠ 0

theorem cast_unit {x : ℤ} :
    (x:ZMod p) ≠ 0 ↔ ¬p ∣ x.natAbs := by
  rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]

theorem initial (hn : GoodTarget n) (nc : c ≠ 0) (hm : 0 < M) :
    ∃ D A, Initial n c M D A := by
  let L := M*n.natAbs*c.natAbs*Nat.factorial 18
  have nz : L ≠ 0 := by have := hn.1;unfold L;positivity
  obtain ⟨D,A,t,h,f,u⟩ := UniformPrimeProgressions.finite_avoidance hn.1 hn.2 L nz
  have z : M ∣ L := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  refine ⟨D,A,t,h.of_isCoprime_of_dvd_left (by exact_mod_cast z),f,?_⟩
  intro p m
  have hp := Nat.prime_of_mem_primeFactors m
  have d := Nat.dvd_of_mem_primeFactors m
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] at h
  have avoid := hp.coprime_iff_not_dvd.mp (h.symm.of_dvd_left d)
  have a : 18 < p := by
    by_contra! e
    exact avoid (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos e) _)
  refine ⟨a,mt (ZMod.natCast_eq_zero_iff ..).mp (fun e => avoid (dvd_trans e z)),
    cast_unit.mpr (fun e => avoid ?_),cast_unit.mpr (fun e => avoid ?_),fun i => ?_⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right e _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right e _) _
  exact cast_unit.mpr (hp.coprime_iff_not_dvd.mp
    ((Int.isCoprime_iff_nat_coprime.mp (u i)).of_dvd_left d))

theorem Initial.prime (g : Initial n c M D A) : ∃ p, p ∈ D.natAbs.primeFactors := by
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (by have := g.size;omega : D.natAbs ≠ 1)
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,d,by have := g.size;omega⟩⟩

theorem Initial.mark_wall (g : Initial n c M D A) (m : p ∈ D.natAbs.primeFactors) :
    (mark A : ZMod p) ≠ 0 ∧ (wall A : ZMod p) ≠ 0 := by
  have hp := Nat.prime_of_mem_primeFactors m
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨large,_,_,_,h⟩ := g.good p m
  have h3 : (3:ZMod p) ≠ 0 :=
    fun e => Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3<p)
      ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using e))
  have hd : (D:ZMod p)=0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
    exact Nat.dvd_of_mem_primeFactors m
  have z : (A 0:ZMod p)^3+(A 1:ZMod p)^3+(A 2:ZMod p)^3=0 := by
    simpa [cube,hd] using congrArg (Int.cast : ℤ → ZMod p) g.level
  constructor
  · intro e
    rw [mark,Int.cast_add] at e
    apply pow_ne_zero 3 (h 2)
    linear_combination z - ((A 0:ZMod p)^2-A 0*A 1+(A 1:ZMod p)^2)*e
  change Int.castRingHom (ZMod p) (barrier (A 0) (A 1) (A 2)) ≠ 0
  rw [barrier_map]
  exact barrier_ne h3 (h 0) (h 1) (h 2) z

#print axioms initial
#print axioms Initial.mark_wall

end Kit

end ThreeCubesResearch.QC
