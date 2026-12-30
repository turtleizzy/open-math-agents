import Dec30NXSyncForce

/-! Choosing each factor with prime support away from a prescribed finite set. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {m n B H D : ℤ} {U R : Eis}

def Admits (n a : ℤ) : Prop := ∀ p : ℕ, p.Prime → (p:ℤ)∣a → At p n

theorem admits_of_good {a : ℤ} (g : Good m n a) (c : IsCoprime a m) :
    Admits n a := by
  intro p hp d
  exact g p hp ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mp
    (restrict c d (dvd_refl _))) d

structure Factor (n B m H : ℤ) (U R : Eis) : Prop where
  base : EqE (B^25) 1 R
  goal : EqE m U R
  unit : IsCoprime R.norm m
  large : |H|<R.norm
  admits : Admits n R.norm

theorem factor (hb : B≠0) (hb3 : 3*n∣B) (hm : m≠0) (c : IsCoprime B m)
    (u : IsCoprime U.norm m) (H : ℤ) :
    ∃ R : Eis, Factor n B m H U R := by
  obtain ⟨l,V,b,v,w,x,y,z⟩ := force hb hm c u H
  obtain ⟨R,r,s,g⟩ := realize₂ (image_one _ _) hb hb3 v w x
  have i := s.of_dvd (dvd_pow_self _ (by decide : 25≠0))
  have k : IsCoprime (1:Eis).norm B := by rw [map_one]; exact isCoprime_one_left
  have a := transfer k (r.of_dvd (dvd_pow_self _ (by decide : 25≠0)))
  exact ⟨R,r,y.trans (i.of_dvd b),restrict (transfer x i) (dvd_refl _) b,z _ i,
    admits_of_good g (a.mul_right (transfer x i))⟩

theorem avoid (hb : B≠0) (hb3 : 3*n∣B) (hm : m≠0) (c : IsCoprime B m)
    (u : IsCoprime U.norm m) (H : ℤ) (d : D≠0) :
    ∃ R : Eis, Factor n B m H U R ∧ IsCoprime R.norm D := by
  obtain ⟨k,l,a,b⟩ := strip d m
  obtain ⟨R,r⟩ := factor (mul_ne_zero hb l) (dvd_mul_of_dvd_left hb3 _)
    hm (c.mul_left a) u H
  refine ⟨R,⟨r.base.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _),
    r.goal,r.unit,r.large,r.admits⟩,?_⟩
  by_contra t
  obtain ⟨p,hp,j,v⟩ := DyadicNorm.common_prime t
  have i := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mp
    (restrict r.unit j (dvd_refl _))
  have e := r.base.of_dvd (dvd_pow (dvd_mul_of_dvd_right (b p hp i v) B) (by decide))
  have y := e.norm.dvd_iff.mpr j
  rw [map_one] at y
  exact (Nat.prime_iff_prime_int.mp hp).not_unit (isUnit_of_dvd_one y)

#print axioms avoid

end Sync

end ThreeCubesResearch.NX
