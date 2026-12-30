import Dec30QCDrawFits
import Dec30QCDrawSlopes

/-! A finite set of ordinary primes together with the fixed exceptional modulus. -/
namespace ThreeCubesResearch.QC

namespace Draw

open Finset

variable {m : ℤ} {A : Anchor m}

structure Pack (A : Anchor m) where
  P : Finset ℕ
  good : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ A.B

namespace Pack

variable (K : Pack A)

def G := ∏ p ∈ K.P, p
def M := A.B^4*K.G

instance fact (p : K.P) : Fact p.val.Prime := ⟨(K.good p.val p.property).1⟩

theorem size (p : K.P) :
    30 ≤ p.val ∧ (m:ZMod p.val) ≠ 0 ∧ (A.c:ZMod p.val) ≠ 0 ∧ (2:ZMod p.val) ≠ 0 :=
  A.ordinary (K.good _ p.property).1 (K.good _ p.property).2

theorem prime (p : K.P) : p.val.Prime := (K.good _ p.property).1

theorem pos : 0 < K.G :=
  prod_pos fun p e => (K.good p e).1.pos

theorem mp : 0 < K.M := Nat.mul_pos (pow_pos A.pos _) K.pos

theorem pair : Set.Pairwise (K.P:Set ℕ) (fun i j => i.Coprime j) := by
  intro i hi j hj n
  exact (Nat.coprime_primes (K.good i hi).1 (K.good j hj).1).mpr n

theorem cp : IsCoprime (A.B:ℤ) (K.G:ℤ) := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
  apply Nat.Coprime.prod_right
  intro p e
  exact ((K.good p e).1.coprime_iff_not_dvd.mpr (K.good p e).2).symm

theorem paste {x y : ℤ} (e : ∀ p : K.P, (x:ZMod p.val) = y) :
    x ≡ y [ZMOD (K.G:ℤ)] := by
  rw [Int.modEq_iff_dvd,G,Nat.cast_prod]
  apply prod_dvd_of_coprime
  · intro p hp q hq n
    change IsCoprime (p:ℤ) (q:ℤ)
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact K.pair hp hq n
  intro p ep
  exact ((ZMod.intCast_eq_intCast_iff ..).mp (e ⟨p, ep⟩)).dvd

theorem prime_to {x : ℤ} (e : ∀ p : K.P, (x:ZMod p.val) ≠ 0) :
    IsCoprime x (K.G:ℤ) := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  apply Nat.Coprime.prod_right
  intro p h
  exact ((K.good p h).1.coprime_iff_not_dvd.mpr (fun d =>
    e ⟨p,h⟩ ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (Int.natCast_dvd.mpr d)))).symm

theorem crt (u : ∀ p : K.P, ZMod p.val) :
    ∃ z : ℤ, ∀ p : K.P, (z:ZMod p.val)=u p := by
  let f : ℕ → ℕ := fun p => if h : p ∈ K.P then (u ⟨p,h⟩).val else 0
  obtain ⟨z,h⟩ := Nat.chineseRemainderOfFinset f id K.P
    (fun p e => (K.good p e).1.ne_zero) K.pair
  refine ⟨z, fun p => ?_⟩
  rw [Int.cast_natCast,(ZMod.natCast_eq_natCast_iff ..).mpr (h p.val p.property)]
  simp [f,p.property]

theorem with_bad (x : ℤ) (u : ∀ p : K.P, ZMod p.val) :
    ∃ z : ℤ, x ≡ z [ZMOD (A.B:ℤ)^4] ∧ ∀ p : K.P, (z:ZMod p.val)=u p := by
  obtain ⟨y,e⟩ := K.crt u
  obtain ⟨z,f,g⟩ := pair_crt K.cp.pow_left x y
  refine ⟨z,f,fun p => ?_⟩
  have dvd : p.val ∣ K.G := dvd_prod_of_mem id p.property
  exact ((ZMod.intCast_eq_intCast_iff ..).mpr
    (g.of_dvd (Int.natCast_dvd_natCast.mpr dvd))).symm.trans (e p)

#print axioms with_bad
#print axioms prime_to
#print axioms paste

end Pack

end Draw

end ThreeCubesResearch.QC
