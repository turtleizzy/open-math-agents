import SquarefreeCubicPositive
import UniformAllTargets
import UniformFirstBaseFree

/-! # Unbounded reduced squarefree denominators in every unit progression

For each admissible integer the denominator can be taken in any specified
unit residue class. It is the exact denominator of one coordinate. All its
prime factors can simultaneously be required to exceed a prescribed bound.
-/
namespace ThreeCubesResearch.SquarefreeDenominatorProgressions

open CubicPath TangentPencil PrimeDenominatorForms UniformPrimeProgressions

def ReducedValue (n : ℤ) (M : ℕ) (r : ℤ) (L : ℕ) : Prop :=
  ∃ (D : ℕ) (W : Point ℤ), L < D ∧ Squarefree D ∧ (D : ZMod M) = r ∧ W 3 = (D : ℤ) ∧
    On n W ∧ (∃ i : Fin 3, IsCoprime (D : ℤ) (W i.castSucc)) ∧
    ∀ p : ℕ, p.Prime → p ∣ D → L < p ∧ (n ≠ 0 → ¬(p : ℤ) ∣ n)

theorem from_pencil {n r : ℤ} {M : ℕ} (hM : M ≠ 0) (hr : IsCoprime (M : ℤ) r)
    (fam : HasPencil n M r) (L : ℕ) : ReducedValue n M r L := by
  obtain ⟨A,B,C,E,i,R,ha,cop,irr,on,cl,hR,bound⟩ := fam
  have unit : IsCoprime (M : ℤ) (A 3) := by
    apply (ZMod.coe_int_isUnit_iff_isCoprime ..).1
    rw [cl]; exact (ZMod.coe_int_isUnit_iff_isCoprime ..).2 hr
  let K := max L (max n.natAbs R.natAbs)
  obtain ⟨x,y,prim,big,sq,res,rough⟩ :=
    SquarefreeCubicPositive.at_endpoint ha cop irr (Nat.pos_of_ne_zero hM) unit K
  let W := atBinary A B C E x y
  let D := (W 3).natAbs
  have big' : (K : ℤ) < W 3 := big
  have den : (D : ℤ) = W 3 := by
    change ((W 3).natAbs : ℤ) = W 3
    rw [Int.natCast_natAbs, abs_of_pos (by omega : 0 < W 3)]
  have lb : K < D := by exact_mod_cast (show (K : ℤ) < (D : ℤ) by rwa [den])
  have primes (p : ℕ) (hp : p.Prime) (dv : p ∣ D) : K < p := by
    by_contra! h
    exact rough p hp h (Int.natCast_dvd.mpr dv)
  refine ⟨D,W,(le_max_left ..).trans_lt lb,sq,?_,den.symm,on x y,⟨i,?_⟩,?_⟩
  · have eq := congrArg (Int.castRingHom (ZMod M)) den
    exact (by simpa using eq : (D : ZMod M) = (W 3 : ℤ)).trans (res.trans cl)
  · rw [den]
    apply Int.isCoprime_iff_nat_coprime.mpr
    apply Nat.coprime_of_dvd
    intro p hp hd hn
    have dv := bound x y p prim (Int.natCast_dvd.mpr hd) (Int.natCast_dvd.mpr hn)
    have small := Nat.le_of_dvd (Int.natAbs_pos.mpr hR) (Int.natCast_dvd.mp dv)
    exact (not_le_of_gt (primes p hp hd)) (small.trans ((le_max_right ..).trans (le_max_right ..)))
  · intro p hp hd
    have hl := primes p hp hd
    refine ⟨(le_max_left ..).trans_lt hl,fun nz dv => ?_⟩
    have small := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.natCast_dvd.mp dv)
    exact (not_le_of_gt hl) (small.trans ((le_max_left ..).trans (le_max_right ..)))

/-- Every admissible integer has rational representations with arbitrarily
large exact squarefree denominators in each unit class. -/
theorem every_unit_class {n : ℤ} (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    {M : ℕ} (hM : M ≠ 0) {r : ℤ} (hr : IsCoprime (M : ℤ) r) (L : ℕ) :
    ReducedValue n M r L := by
  by_cases nz : n = 0
  · subst n
    let : NeZero M := ⟨hM⟩
    have hu : IsUnit (r : ZMod M) := (ZMod.coe_int_isUnit_iff_isCoprime ..).2 hr
    obtain ⟨p,pl,pr,pc⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu L
    let W : Point ℤ := ![1,-1,0,(p:ℤ)]
    refine ⟨p,W,pl,pr.squarefree,pc,rfl,?_,⟨0,isCoprime_one_right⟩,?_⟩
    · change (1:ℤ)^3+(-1)^3+0^3=0*(p:ℤ)^3; norm_num
    · intro q hq hd
      have eq : q = p := (Nat.prime_dvd_prime_iff_eq hq pr).mp hd
      exact ⟨eq ▸ pl,fun nh => (nh rfl).elim⟩
  · obtain ⟨e,he,res⟩ := PrimitiveCubicValues.unit_lift (N:=6*M) (Nat.mul_ne_zero (by decide) hM)
      (dvd_mul_left M 6) hr
    push_cast at he
    have cl : (e : ZMod M) = r := (ZMod.intCast_eq_intCast_iff ..).2 res
    have centers := centers_of_base UniformProjection.first_base_free n nz hn M hM e he
    exact from_pencil hM hr (pencil_from_local_center hM he cl centers) L

#print axioms from_pencil
#print axioms every_unit_class
end ThreeCubesResearch.SquarefreeDenominatorProgressions
