import Dec27UnscaledTame
import Mathlib.Data.Nat.Factorization.Induction

/-! The smooth scaling direction lifts to every tame modulus. -/
namespace ThreeCubesResearch.Unscaled
open GUCone.Approx

variable {p : ℕ} [Fact p.Prime] {n m r a b c d x y : ℤ}

private theorem cop (h : (x:ZMod p)≠0) : IsCoprime (p:ℤ) x := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,
    (show p.Prime from Fact.out).coprime_iff_not_dvd]
  intro bad
  exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natAbs_dvd_natAbs.mp (by simpa)))

private theorem change (u m t z : ℤ) (hz : z ≡ 1 [ZMOD u]) (hm : u∣m) :
    val n (x*(z+m*t)^3) y-n ≡ val n (x*z^3) y-n+m*t*(9*(x*y*(2*x+y-2*n)))
      [ZMOD m*u] := by
  have ht := Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hm t)
  have hu : z+m*t ≡ 1 [ZMOD u] := by simpa using hz.add ht
  have e : (z+m*t)^3+z^3-2 ≡ 0 [ZMOD u] := by
    simpa using (((hu.pow 3).add (hz.pow 3)).sub_right 2)
  have f : 3*z^2+3*z*(m*t)+(m*t)^2-3 ≡ 0 [ZMOD u] := by
    simpa using (((((hz.pow 2).mul_left 3).add (ht.mul_left (3*z))).add (ht.pow 2)).sub_right 3)
  obtain ⟨i,hi⟩ := Int.modEq_zero_iff_dvd.mp e
  obtain ⟨j,hj⟩ := Int.modEq_zero_iff_dvd.mp f
  let C := x*((z+m*t)^3+z^3)+y-2*n
  refine Int.modEq_iff_dvd.mpr ⟨-3*x*y*t*(j*C+3*x*i),?_⟩
  unfold val C
  linear_combination -3*x*y*m*t*(hj*(x*((z+m*t)^3+z^3)+y-2*n)+3*x*hi)

structure Seed (n s m a b c d : ℤ) : Prop where
  ux : IsCoprime m (bin n a b)
  uy : IsCoprime m (bin n c d)
  eq : val s (bin n a b) (bin n c d) ≡ n [ZMOD m]

theorem power (np : p≠3) (n : ℤ) (k : ℕ) :
    ∃ a b c d : ℤ, Seed n n ((p:ℤ)^k) a b c d := by
  obtain ⟨a,b,c,d,he⟩ := ready np (n:ZMod p)
  obtain ⟨A,rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨B,rfl⟩ := ZMod.intCast_surjective b
  obtain ⟨C,rfl⟩ := ZMod.intCast_surjective c
  obtain ⟨D,rfl⟩ := ZMod.intCast_surjective d
  let X := bin n A B
  let Y := bin n C D
  have h : ((X*Y*(2*X+Y-2*n):ℤ):ZMod p) ≠ 0 ∧ ((val n X Y:ℤ):ZMod p)=n := by
    unfold X Y val bin
    push_cast
    exact he
  have h3 : IsCoprime (p:ℤ) 3 := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,show (3:ℤ).natAbs=3 by decide]
    exact (Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_three).mpr np
  have h9 : IsCoprime (p:ℤ) 9 := by rw [show (9:ℤ)=3^2 by decide];exact h3.pow_right
  have hc := cop h.1
  let F (z : ℤ) := val n (X*z^3) Y-n
  have h1 : (p:ℤ) ∣ F 1 := by
    simpa [F] using ((ZMod.intCast_eq_intCast_iff ..).mp h.2).symm.dvd
  obtain ⟨z,hz,hf⟩ := lift 1 _ (h9.mul_right hc) h1
    (fun z m t => change _ m t z) k
  have cz := coprime_mod hz (isCoprime_one_right)
  have eq : bin n (A*z) (B*z) = X*z^3 := by unfold X bin; ring
  refine ⟨A*z,B*z,C,D,?_,?_,?_⟩
  · rw [eq]
    exact (hc.of_mul_right_left.of_mul_right_left.mul_right cz.pow_right).pow_left
  · exact hc.of_mul_right_left.of_mul_right_right.pow_left
  rw [eq]
  exact (Int.modEq_iff_dvd.mpr hf).symm

#print axioms power
end ThreeCubesResearch.Unscaled
