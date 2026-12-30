import Dec30QCPatchBudget

/-! A sufficiently large matched multiplier makes the tangent-plane congruence an equality at the denominator prime. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ R Y M H r g h : ℕ}

theorem Range.above (b : Range R Q) (f : Frame X R Z) : R < Q :=
  (le_self_pow₀ f.rpos (by decide : (100:ℕ) ≠ 0)).trans_lt b.lo

theorem Range.pq (b : Range R Q) : 0 < Q := (Nat.zero_le _).trans_lt b.lo

theorem Range.beyond (b : Range R Q) (f : Frame X R Z) (m : 0 < M) : R < M*Q^2 :=
  (b.above f).trans_le ((le_self_pow₀ b.pq (by decide : (2:ℕ) ≠ 0)).trans
    (Nat.le_mul_of_pos_left _ m))

set_option exponentiation.threshold 2500 in
theorem Range.plane (b : Range R Q) (f : Frame X R Z) (w : R^2000 < M) :
    (R:ℤ)^12*(↑(M*Q^2:ℕ):ℤ)^4 < ((M:ℤ)^2)^3 := by
  have r := f.rpos
  have pm := (pow_pos r 2000).trans w
  have a : R^12*Q^8 < M^2 := by
    calc
      _ ≤ R^12*(R^101)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b.hi 8)
      _ = R^820 := by rw [← pow_mul,← pow_add]
      _ ≤ R^2000 := Nat.pow_le_pow_right r (by decide)
      _ < M := w
      _ ≤ _ := le_self_pow₀ pm (by decide)
  exact_mod_cast (show R^12*(M*Q^2)^4 < (M^2)^3 from
    (show R^12*(M*Q^2)^4=R^12*Q^8*M^4 by ring).trans_lt
      ((Nat.mul_lt_mul_of_pos_right a (pow_pos pm 4)).trans_eq (by ring)))

theorem Screen.plane (s : Screen n T D A d X R Z) (b : Range R Q)
    (c : Supply d (Z^95) M) (w : R^2000 < M) :
    polar (A-D • T (M*Q^2)) A=0 := by
  have hr := b.beyond s.frame c.pos
  have hq : 0 < M*Q^2 := Nat.zero_lt_of_lt hr
  have e := s.tests.cover s.row (pow_pos s.frame.zpos 95) c hq (dvd_mul_right _ _)
  have v := Rotor.contact s.row hq s.level (dvd_mul_right _ _) e
  have h : Rotor.Plane D A (T (M*Q^2))=0 := by
    apply MeshSharp.zero_of_small_dvd v
    by_contra! k
    exact ((pow_le_pow_left₀ (sq_nonneg _) k 3).trans (s.tangent hr)).not_gt
      (b.plane s.frame w)
  exact (mul_eq_zero.mp h).resolve_left (by decide)

theorem Screen.anchor (s : Screen n T D A d X R Z) (b : Range R Q)
    (c : Supply d (Z^95) M) (w : R^2000 < M) (hp : p.Prime)
    (hd : (p:ℤ) ∣ D) (e : ∃ j : ℕ, Q=p^j) (red : Axes.Reduced D A) (nz : A 0 ≠ 0) :
    Pole n D A (T (M*Q^2)) p (Q^2) := by
  have r := b.beyond s.frame c.pos
  have hq : 0 < M*Q^2 := Nat.zero_lt_of_lt r
  refine ⟨hp,?_,hd,red,s.level,s.dn,s.nn,nz,?_,s.plane b c w⟩
  · obtain ⟨j,rfl⟩ := e
    exact ⟨j*2,(pow_mul p j 2).symm⟩
  · exact (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans
      ((Rotor.see s.row).value_down hq (dvd_mul_left _ _))

#print axioms Screen.anchor

end
end Patch

end ThreeCubesResearch.QC
