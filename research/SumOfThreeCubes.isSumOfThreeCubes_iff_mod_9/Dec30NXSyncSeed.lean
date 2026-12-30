import Dec30NXSyncPrepare

/-! The four signed residue classes supply the extra base congruence. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {m n B s : ℤ} {T R : Eis}

theorem seed (h : Positive n) (hb : B≠0) :
    ∃ x z : ℤ, Bound B 2 z ∧ Bound B 1 (line x).norm ∧
      z^3+(line x).norm ≡ n [ZMOD B^25] ∧ Image (B^30) n (line x) := by
  have i := (positive h).all (B.natAbs^30) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hb))
  rw [Nat.cast_pow] at i
  obtain ⟨x,z,A,C,D,a,b,f,r⟩ := i
  have p : B∣(B.natAbs:ℤ) := Int.dvd_natAbs.mpr (dvd_refl _)
  have q := p.trans (dvd_pow_self _ (by decide : 30≠0))
  exact ⟨x,z,fun t ht v => a t ht (v.trans q),fun t ht v => b t ht (v.trans q),
    f.of_dvd ((pow_dvd_pow_of_dvd p _).trans (pow_dvd_pow _ (by decide))),
    A,C,D,r.of_dvd (pow_dvd_pow_of_dvd p _)⟩

theorem bind_all (h : Positive n) (hb : B≠0) (hb3 : 3*n∣B) (hm : m≠0) (c : IsCoprime B m)
    (j : IsCoprime T.norm m) (e : s^3+T.norm ≡ n [ZMOD m])
    (r : EqE (B^25) 1 R) (u : IsCoprime R.norm m) (d : Admits n R.norm) (H : ℤ) :
    ∃ Y : Eis, ∃ z : ℤ, (1:ℤ) ≡ mark Y [ZMOD B] ∧ EqE m T (R*Y) ∧ s ≡ z [ZMOD m] ∧
      z^3+(R*Y).norm=n ∧ H < |z| := by
  obtain ⟨x,z,a,b,f,g⟩ := seed h hb
  obtain ⟨Y,v,l,t,_,i,j',p⟩ := fiber hb hb3 hm c a b f g j e r u d H
  exact ⟨Y,v,by simpa [mark,line] using l.mark',t,i,j',p⟩

#print axioms bind_all

end Sync

end ThreeCubesResearch.NX
