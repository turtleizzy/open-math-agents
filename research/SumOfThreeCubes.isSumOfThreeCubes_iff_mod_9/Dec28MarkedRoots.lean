import Dec28MarkedAngle
import Dec27TransferInput
import Dec28RelativeTwist

/-! Combine the two local equations for coprime moving norm factors. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D t Y d β : ℤ} {P M : ℕ} {U : Vec ℤ} {T : Eis}
variable {m v : ℤ} {S : Eis}

structure Roots (n d : ℤ) : Prop where
  cube : ∃ q : ℤ, q^3 ≡ n [ZMOD d]
  quad : ∃ j : ℤ, j^2 ≡ -3 [ZMOD d]

theorem roots_of_good (r : Range n P M) (h : Level n) (g : Good n P d) : Roots n d := by
  obtain ⟨q,_,_,e⟩ := inputs r h g 0
  have sp : CRSplit.Split d := fun p pp pd => (g.prime p pp pd).2.1
  exact ⟨⟨q,(Int.modEq_iff_dvd.mpr e).symm⟩,sp.sqrt⟩

theorem roots_six (n v : ℤ) : Roots n (normSix n v) :=
  ⟨⟨-3*n*v^2,Int.modEq_iff_dvd.mpr ⟨n,by unfold normSix;ring⟩⟩,
    ⟨9*n*v^3,Int.modEq_iff_dvd.mpr ⟨-3,by unfold normSix;ring⟩⟩⟩

theorem Roots.mul (a : Roots n d) (b : Roots n m) (cp : IsCoprime d m) :
    Roots n (d*m) := by
  have both (l : ℕ) (c : ℤ) (h : ∃ x : ℤ, x^l ≡ c [ZMOD d])
      (g : ∃ y : ℤ, y^l ≡ c [ZMOD m]) : ∃ z : ℤ, z^l ≡ c [ZMOD d*m] := by
    obtain ⟨x,ex⟩ := h
    obtain ⟨y,ey⟩ := g
    obtain ⟨z,j,k⟩ := NormLift.crt cp x y
    exact ⟨z,Int.modEq_iff_dvd.mpr (cp.mul_dvd
      (Int.modEq_iff_dvd.mp ((j.symm.pow l).trans ex))
      (Int.modEq_iff_dvd.mp ((k.symm.pow l).trans ey)))⟩
  exact ⟨both 3 n a.cube b.cube,both 2 (-3) a.quad b.quad⟩

theorem local_of_roots (r : Range n P M) (h : Roots n T.norm) (p : 0<T.norm)
    (cp : IsCoprime T.norm (guardValue n C D)) (e : IsCoprime T.norm (4*(M:ℤ))) :
    Local n C D (4*M) T := by
  obtain ⟨j,ej⟩ := h.quad
  obtain ⟨q,eq⟩ := h.cube
  have th : IsCoprime T.norm (3:ℤ) :=
    e.of_mul_right_right.of_isCoprime_of_dvd_right
      ((r.primes Nat.prime_three).mpr (by have := r.seven;omega))
  have j2 := cop_mod th.neg_right ej.symm
  have jc := j2.of_isCoprime_of_dvd_right (dvd_pow_self j (by decide : 2≠0))
  exact ⟨p,cp.of_mul_right_right.mul_right e,⟨q,Int.modEq_iff_dvd.mp eq⟩,
    ⟨j,ej,jc.mul_right cp.of_mul_right_left⟩⟩

#print axioms roots_of_good
#print axioms Roots.mul
#print axioms local_of_roots

end ThreeCubesResearch.CubicBalance
