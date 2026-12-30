import Dec30NXSyncNorm

/-! Joint local image theorems for the Eisenstein and cubic norms. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {m n a b : ℤ} {X Y : Eis}

theorem image_merge (c : IsCoprime a b) (i : Image a n X) (j : Image b n Y) :
    ∃ Z : Eis, EqE a X Z ∧ EqE b Y Z ∧ Image (a*b) n Z := by
  obtain ⟨A,B,C,p⟩ := i
  obtain ⟨D,E,F,q⟩ := j
  obtain ⟨Z,s,f⟩ := EqE.crt' c X Y
  obtain ⟨R,i1,j1⟩ := EqE.crt' c A D
  obtain ⟨S,i2,j2⟩ := EqE.crt' c B E
  obtain ⟨T,i3,j3⟩ := EqE.crt' c C F
  exact ⟨Z,s,f,R,S,T,EqE.joint c (((s.mul_left _).symm.trans p).trans (EqE.norm3' _ i1 i2 i3))
    (((f.mul_left _).symm.trans q).trans (EqE.norm3' _ j1 j2 j3))⟩

def Complete (m : ℤ) : Prop :=
  (∀ n : ℤ, IsCoprime 3 m → IsCoprime n m → ∃ X : Eis, X.norm ≡ n [ZMOD m]) ∧
  (∀ n : ℤ, IsCoprime (3*n) m → ∀ X : Eis, IsCoprime X.norm m → Image m n X)

theorem complete_mul (c : IsCoprime a b) (i : Complete a) (j : Complete b) :
    Complete (a*b) := by
  constructor
  · intro n l u
    obtain ⟨X,r⟩ := i.1 n l.of_mul_right_left u.of_mul_right_left
    obtain ⟨Y,s⟩ := j.1 n l.of_mul_right_right u.of_mul_right_right
    obtain ⟨Z,p,q⟩ := EqE.crt' c X Y
    exact ⟨Z,merge c (p.norm.symm.trans r) (q.norm.symm.trans s)⟩
  intro n l X u
  obtain ⟨Z,p,q,A,B,C,f⟩ := image_merge c
    (i.2 n l.of_mul_right_left X u.of_mul_right_left)
    (j.2 n l.of_mul_right_right X u.of_mul_right_right)
  exact ⟨A,B,C,((EqE.joint c p q).mul_left _).trans f⟩

theorem complete : ∀ m : ℕ, m≠0 → Complete m := by
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_
  · intro p k hp hk _
    let : Fact p.Prime := ⟨hp⟩
    rw [Nat.cast_pow]
    have f := Nat.prime_iff_prime_int.mp hp
    have g {a : ℤ} (v : IsCoprime a ((p:ℤ)^k)) := restrict v (dvd_refl _) (dvd_pow_self _ hk.ne')
    have t {a : ℤ} (v : IsCoprime a ((p:ℤ)^k)) := f.coprime_iff_not_dvd.mp (g v).symm
    constructor
    · intro n l u
      exact finite_power (t l) (g u) k
    intro n l X u
    by_cases q : At p n
    · exact image_power (lift_at q (t l.of_mul_left_right) (t l.of_mul_left_left) hp)
        (g l.of_mul_left_right) _ _
    exact image_noncube q (g u) hk.ne'
  · exact fun i => (i rfl).elim
  · intro _
    rw [Nat.cast_one]
    exact ⟨fun _ _ _ => ⟨0,Int.modEq_iff_dvd.mpr (one_dvd _)⟩,
      fun _ _ _ _ => ⟨0,0,0,⟨Int.modEq_iff_dvd.mpr (one_dvd _),
        Int.modEq_iff_dvd.mpr (one_dvd _)⟩⟩⟩
  intro a b v w c i j _
  rw [Nat.cast_mul]
  exact complete_mul (Int.isCoprime_iff_nat_coprime.mpr (by simpa using c)) (i (by omega)) (j (by omega))

#print axioms complete

end Sync

end ThreeCubesResearch.NX
