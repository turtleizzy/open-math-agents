import Dec30NXQNear

/-! The tangent congruences do not require primitivity. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual CubicJacobi CubicLocal CubicFrobenius QuadraticAlgebra

set_option maxHeartbeats 2000000

namespace Tangent

variable {n : ℤ} {C : Eis}

theorem Near.tame (i : Near n C) (j : ¬3∣C.im) : n%9=1 ∨ n%9=8 := by
  have h : ¬3∣n := fun q => j (i.real 3 Nat.prime_three q)
  obtain ⟨m,z,e,g⟩ := i.reduce (by omega)
  have k : ¬3∣z := by
    intro l
    exact h (e ▸ dvd_mul_of_dvd_right (dvd_pow l (by decide : (3:ℕ)≠0)) m)
  have a := g.unit_residue j
  rw [e,Int.mul_emod]
  rcases DyadicNorm.cubic z with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · omega
  · rw [v];simp;omega
  rw [v];omega

theorem Near.wild (i : Near n C) (q : 3∣n) (j : ¬9∣n) : 9∣C.im := by
  obtain ⟨m,z,e,g⟩ := i.reduce (by omega)
  rw [e] at q j
  have a : 3∣m := by
    rcases Int.prime_three.dvd_or_dvd q with o|o
    · exact o
    obtain ⟨b,l⟩ := Int.prime_three.dvd_of_dvd_pow o
    exact (j ⟨3*m*b^3,by rw [l];ring⟩).elim
  exact g.wild a (fun h => j (dvd_mul_of_dvd_left h _))

def L (a b d : ℤ) : Eis := ⟨a+d,a-b+2*d⟩

variable {a b d : ℤ}

theorem cubic_norm (e : (a-b)*(a*b-1)=d^3) :
    (a-b)*((L a b d).norm-1)=(d+(a-b))^3 := by
  rw [norm_formula]
  dsimp [L]
  linear_combination e

theorem near_of (e : (a-b)*(a*b-1)=d^3) (t : ¬3∣a+b) : Near (a-b) (L a b d) := by
  refine ⟨⟨_,cubic_norm e⟩,?_,?_⟩
  · have k : ¬3∣(L a b d).re+(L a b d).im := by dsimp [L];omega
    intro h
    apply k
    apply Int.prime_three.dvd_of_dvd_pow (n:=2)
    rw [show ((L a b d).re+(L a b d).im)^2=(L a b d).norm+
        3*((L a b d).re*(L a b d).im) by rw [norm_formula];ring]
    exact dvd_add h (dvd_mul_right _ _)
  intro p hp q
  have h := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
    (show (p:ℤ)∣d^3 by rw [←e];exact dvd_mul_of_dvd_left q _)
  exact dvd_add q (dvd_mul_of_dvd_right h _)

#print axioms Near.tame
#print axioms Near.wild
#print axioms near_of
end Tangent

end ThreeCubesResearch.NX
