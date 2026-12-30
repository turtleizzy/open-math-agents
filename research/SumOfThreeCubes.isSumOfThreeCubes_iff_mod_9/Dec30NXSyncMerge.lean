import Dec30NXSyncCRT

/-! Lifting a local cubic norm with a prescribed class at an arbitrary coprime modulus. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {m n B : ℤ} {X U : Eis}

theorem complete_int (h : m≠0) : Complete m := by
  have i := complete m.natAbs (Int.natAbs_ne_zero.mpr h)
  have s : m∣(m.natAbs:ℤ) := Int.dvd_natAbs.mpr (dvd_refl m)
  have t : (m.natAbs:ℤ)∣m := Int.dvd_natAbs.mp (dvd_refl _)
  constructor
  · intro n e f
    obtain ⟨X,j⟩ := i.1 n (restrict e (dvd_refl _) t) (restrict f (dvd_refl _) t)
    exact ⟨X,j.of_dvd s⟩
  intro n e X f
  obtain ⟨A,C,R,j⟩ := i.2 n (restrict e (dvd_refl _) t) X (restrict f (dvd_refl _) t)
  exact ⟨A,C,R,j.of_dvd s⟩

def Good (m n a : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬(p:ℤ)∣m → (p:ℤ)∣a → At p n

theorem realize (s : Image (B^30) n X) (hb : B≠0) (hb3 : 3∣B) :
    ∃ Y : Eis, EqE (B^25) X Y ∧ Good B n Y.norm := by
  obtain ⟨A,C,R,j⟩ := s
  obtain ⟨T,l,k⟩ := first (pow_ne_zero 30 hb) n A C R
  have d : 27*B^25∣B^30 := by
    rw [show B^30=B^5*B^25 by ring]
    exact mul_dvd_mul ((pow_dvd_pow_of_dvd hb3 3).trans (pow_dvd_pow _ (by decide : 3≤5))) (dvd_refl _)
  obtain ⟨Y,v,w⟩ := clear ((j.trans l).of_dvd d)
  refine ⟨Y,v,?_⟩
  intro p hp i b
  apply k p hp (fun h => i ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h))
  rw [w,map_mul]
  exact dvd_mul_of_dvd_right b _

theorem realize₂ (s : Image (B^30) n X) (hb : B≠0) (hb3 : 3*n∣B)
    (hm : m≠0) (c : IsCoprime B m) (u : IsCoprime U.norm m) :
    ∃ Y : Eis, EqE (B^25) X Y ∧ EqE (m^25) U Y ∧ Good (B*m) n Y.norm := by
  obtain ⟨Z,a,b,r⟩ := image_merge (c.pow (m:=30) (n:=30)) s
    ((complete_int (pow_ne_zero 30 hm)).2 n ((restrict c hb3 (dvd_refl _)).pow_right) U u.pow_right)
  rw [←mul_pow] at r
  obtain ⟨Y,i,j⟩ := realize r (mul_ne_zero hb hm)
    (dvd_mul_of_dvd_left ((dvd_mul_right _ _).trans hb3) _)
  rw [mul_pow] at i
  exact ⟨Y,(a.of_dvd (pow_dvd_pow _ (by decide : 25≤30))).trans (i.of_dvd (dvd_mul_right _ _)),
    (b.of_dvd (pow_dvd_pow _ (by decide : 25≤30))).trans (i.of_dvd (dvd_mul_left _ _)),j⟩

#print axioms realize₂

end Sync

end ThreeCubesResearch.NX
