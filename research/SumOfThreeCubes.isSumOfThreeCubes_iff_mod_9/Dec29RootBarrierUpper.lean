import Dec29RootBarrierLevel

/-! The all-moduli construction attains exponent 3/2 for every admissible integer. -/
namespace ThreeCubesResearch.RootBarrier

open Stride FX.Mesh QuadLift Seven DyadicCount XS

def AtRate (n : ℤ) (a b : ℕ) :=
  ∃ T, Row n T ∧ Centered T ∧ Slow a b T

variable {n C D : ℤ} {A : Vec} {T : ℕ → Vec} {a b : ℕ}

theorem on_progression (f : Family n D A C T) (g : Good n D A) : Centered T := by
  have p := g.big
  refine ⟨D,A,D.natAbs^2,by omega,by positivity,fun r i => ?_⟩
  let q := 1+D.natAbs^2*r
  have y : IsCoprime D (q:ℤ) := by
    refine ⟨-D*(r:ℤ),1,?_⟩
    unfold q
    push_cast
    rw [sq_abs]
    ring
  obtain ⟨G,B,t,u,_,_,v,_⟩ := f.data q (by unfold q;omega)
  have z : B=1 := by
    have l : B.Coprime q := by
      simpa [Int.isCoprime_iff_nat_coprime] using u.bcop y
    exact l.eq_one_of_dvd (by rw [←u.eq];exact dvd_mul_left _ _)
  have d := u.eq
  rw [z,mul_one] at d
  exact dvd_sub_comm.mp (by simpa only [d,Pi.smul_apply,smul_eq_mul] using (v.good i).dvd :
    (q:ℤ)∣A i-D*T q i)

theorem three_halves (f : Family n D A C T) : Slow 1 2 T := by
  refine ⟨C^2,0,fun q h => ?_⟩
  have u : sz (T q)≤ C*q*(q.sqrt:ℤ) := by
    apply FX.Mesh.bound
    simpa [Box] using f.bound (m:=1) (by exact ⟨0,1,by simp⟩) Nat.one_pos h
  apply (pow_le_pow_left₀ (sz_nonneg _) u 2).trans
  rw [mul_pow,mul_pow]
  have y : (q.sqrt:ℤ)^2≤(q:ℤ) := by exact_mod_cast Nat.sqrt_le' q
  exact (mul_le_mul_of_nonneg_left y (by positivity : (0:ℤ)≤ C^2*(q:ℤ)^2)).trans_eq (by ring)

theorem attained (e : Represented n) (a b : ℕ) : AtRate n a b := by
  obtain ⟨x,y,z,r⟩ := e
  let X : Vec := ![x,y,z]
  have h : cube X=n := r
  refine ⟨fun _ => X,⟨fun _ _ _ _ _ _ => by simp,fun _ _ => by simp [h]⟩,
    ⟨1,X,1,by decide,by decide,fun _ i => by simp⟩,sz X^b,0,fun q v => ?_⟩
  exact le_mul_of_one_le_right (pow_nonneg (sz_nonneg X) _)
    (one_le_pow₀ (by omega))

#print axioms on_progression
#print axioms three_halves
#print axioms attained

end ThreeCubesResearch.RootBarrier
