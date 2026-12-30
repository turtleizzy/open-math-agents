import Dec30QCRayRational

/-! A simultaneous specialization with primitive denominator and a nonsingular square-coordinate matrix. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

variable {n c D : ℤ} {M p : ℕ} {A : Vec}

def K0 (n c : ℤ) (m : ℕ) := 3*n*c*(m:ℤ)^3
def guardVal (A : Vec) (n c : ℤ) (m : ℕ) := rg (A 0) (A 1) (A 2) (K0 n c m)

noncomputable def avoidVal (A : Vec) (M : ℕ) := (mark A*M*wall A).natAbs

theorem Initial.avoidVal_ne (g : Initial n c M D A) (m : p ∈ D.natAbs.primeFactors) :
    (avoidVal A M:ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors m⟩
  obtain ⟨s,r⟩ := g.mark_wall m
  have u := (g.good p m).2.1
  rw [Ne,ZMod.natCast_eq_zero_iff,avoidVal,←cast_unit,Int.cast_mul,Int.cast_mul,Int.cast_natCast]
  exact mul_ne_zero (mul_ne_zero s u) r

theorem Initial.specialize (g : Initial n c M D A) (N : ℕ) :
    ∃ m : ℕ, N < m ∧ mark A*M*wall A ∣ (m:ℤ) ∧ IsCoprime D (guardVal A n c m) := by
  let L := avoidVal A M
  obtain ⟨u,hu⟩ := g.prime
  have pos : 0 < L := Nat.pos_of_ne_zero fun e => g.avoidVal_ne hu
    (by rw [show avoidVal A M=0 from e,Nat.cast_zero])
  let desired (p : ℕ) (z : ZMod p) : Prop := p ∈ D.natAbs.primeFactors →
      rg (A 0:ZMod p) (A 1) (A 2) (3*n*c*(L:ZMod p)^3*z^3) ≠ 0
  have select (p : ℕ) : ∃ z : ZMod p, desired p z := by
    by_cases m : p ∈ D.natAbs.primeFactors
    · have hp := Nat.prime_of_mem_primeFactors m
      let : Fact p.Prime := ⟨hp⟩
      obtain ⟨large,_,hn,hc,h⟩ := g.good p m
      have hl : (L:ZMod p) ≠ 0 := g.avoidVal_ne m
      have h3 : (3:ZMod p) ≠ 0 :=
        fun e => Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3 < p)
          ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using e))
      obtain ⟨z,hz⟩ := choose_local hp large (A 0) (A 1) (A 2) (3*n*c*(L:ZMod p)^3)
        (h 2) (mul_ne_zero (mul_ne_zero (mul_ne_zero h3 hn) hc) (pow_ne_zero _ hl))
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun h => (m h).elim⟩
  choose z hz using select
  obtain ⟨t,b,e⟩ := choose_res D.natAbs z N
  refine ⟨L*t,b.trans_le (Nat.le_mul_of_pos_left t pos),?_,?_⟩
  · rw [Nat.cast_mul]
    apply dvd_mul_of_dvd_left
    unfold L avoidVal
    rw [Int.natCast_natAbs]
    exact (dvd_abs ..).mpr (dvd_refl _)
  rw [Int.isCoprime_iff_nat_coprime]
  apply Nat.coprime_of_dvd'
  intro p hp d k
  have m := Nat.mem_primeFactors.mpr ⟨hp,d,by have := g.size;omega⟩
  apply False.elim
  apply hz p m
  have bad : (guardVal A n c (L*t):ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
    exact k
  have k0 : (K0 n c (L*t):ZMod p)=3*n*c*(L:ZMod p)^3*z p^3 := by
    simp [K0,e p m,mul_pow,mul_assoc]
  simpa [guardVal,rg,rc,k0] using bad

#print axioms Initial.specialize

end Kit

end ThreeCubesResearch.QC
