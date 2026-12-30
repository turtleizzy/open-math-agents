import Dec30NXSolidSeed

/-! Combining the prime-power inputs without losing the two valuation bounds. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

variable {m n t : ℤ} {x y : ℤ}

theorem line_cong (e : x ≡ y [ZMOD m]) : EqE m (line x) (line y) :=
  ⟨e, (Int.ModEq.refl 1).sub e⟩

theorem bound_merge {k : ℕ} (i : Bound m k x) (j : Bound n k y) {z : ℤ}
    (v : x ≡ z [ZMOD m^(k+1)]) (w : y ≡ z [ZMOD n^(k+1)]) : Bound (m*n) k z := by
  intro p hp q b
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd q with a|a
  · exact i p hp a ((v.of_dvd (pow_dvd_pow_of_dvd a _)).dvd_iff.mpr b)
  exact j p hp a ((w.of_dvd (pow_dvd_pow_of_dvd a _)).dvd_iff.mpr b)

theorem Seed.product (i : Seed t m) (j : Seed t n) (c : IsCoprime m n) : Seed t (m*n) := by
  obtain ⟨a,b,A,C,R,h,k,p,v⟩ := i
  obtain ⟨d,e,D,E,F,u,l,q,w⟩ := j
  obtain ⟨x,g,r⟩ := crt (c.pow (m:=2) (n:=2)) a d
  obtain ⟨z,s,f⟩ := crt (c.pow (m:=3) (n:=3)) b e
  obtain ⟨X,i1,j1⟩ := EqE.crt' c A D
  obtain ⟨Y,i2,j2⟩ := EqE.crt' c C E
  obtain ⟨Z,i3,j3⟩ := EqE.crt' c R F
  have a1 := line_cong (g.of_dvd (dvd_pow_self _ (by decide)))
  have a2 := line_cong (r.of_dvd (dvd_pow_self _ (by decide)))
  have b1 := s.of_dvd (dvd_pow_self _ (by decide))
  have b2 := f.of_dvd (dvd_pow_self _ (by decide))
  exact ⟨x,z,X,Y,Z,bound_merge h u s f,
    bound_merge k l (line_cong g).norm (line_cong r).norm,
    merge c (((b1.pow 3).add a1.norm).symm.trans p) (((b2.pow 3).add a2.norm).symm.trans q),
    EqE.joint c (((a1.mul_left _).symm.trans v).trans (EqE.norm3' _ i1 i2 i3))
      (((a2.mul_left _).symm.trans w).trans (EqE.norm3' _ j1 j2 j3))⟩

theorem Seed.one (t : ℤ) : Seed t 1 := by
  have b (k : ℕ) : Bound 1 k 0 := fun _ hp i =>
    ((Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one i)).elim
  exact ⟨0,0,0,0,0,b _,fun _ hp i =>
    ((Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one i)).elim,
    Int.modEq_iff_dvd.mpr (one_dvd _),⟨Int.modEq_iff_dvd.mpr (one_dvd _),
      Int.modEq_iff_dvd.mpr (one_dvd _)⟩⟩

def Inputs (t : ℤ) : Prop :=
  ∀ p : ℕ, [Fact p.Prime] → ∀ k : ℕ, k≠0 → Seed t ((p:ℤ)^k)

theorem Inputs.all (u : Inputs t) : ∀ m : ℕ, m≠0 → Seed t m := by
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_
  · intro p k hp hk _
    let : Fact p.Prime := ⟨hp⟩
    rw [Nat.cast_pow]
    exact u p k hk.ne'
  · exact fun i => (i rfl).elim
  · exact fun _ => by simpa using Seed.one t
  intro a b v w c i j _
  rw [Nat.cast_mul]
  exact (i (by omega)).product (j (by omega))
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using c))

theorem Inputs.reach (u : Inputs t) (h : t≠0) (i : m≠0) : Reach t 1 m := by
  let B := (3*t*m).natAbs
  have w : B≠0 := Int.natAbs_ne_zero.mpr (by exact mul_ne_zero (mul_ne_zero (by decide) h) i)
  have j := u.all (B^30) (pow_ne_zero _ w)
  rw [Nat.cast_pow] at j
  exact apply_seed j (by exact_mod_cast w)
    (Int.dvd_natAbs.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
    (Int.dvd_natAbs.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
    (Int.dvd_natAbs.mpr (dvd_mul_left _ _))

#print axioms Inputs.reach

end Solid

end ThreeCubesResearch.NX
