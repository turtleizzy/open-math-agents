import Dec30HAProbeUnit

/-! Double precision of the affine reading at the pole modulus. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Splice LC
variable {X Y U V R : Vec} {t : ℤ}

theorem power_cut (s : Cut D q g B) (j : ℕ) : Cut D (q^j) (g^j) (B^j) := by
  obtain ⟨k,e⟩ := s.power
  refine ⟨by rw [←mul_pow,s.eq],Nat.pow_pos s.gp,Nat.pow_pos s.bp,?_,k*j,?_⟩
  · rw [Nat.cast_pow];exact s.dg.pow_right
  rw [Nat.cast_pow,pow_mul]
  exact pow_dvd_pow_of_dvd e j

theorem Anchor.exact (x : Anchor n) (s : Cut x.D q g B) (v : Hit n x.points q X) :
    ∃ t, x.D ∣ t-1 ∧ (B:ℤ)^2 ∣ t^2-disc x.D ∧
      Same B (denom n x.D x.A t • X) (point n x.D x.A t) := by
  have hq : 0 < q := s.eq ▸ Nat.mul_pos s.gp s.bp
  have h2 : 0 < q^2 := Nat.pow_pos hq
  have u : Hit n x.points (q^2) (x.points (q^2)) :=
    ⟨fun i => by simp,x.row.precise _ h2⟩
  obtain ⟨t,z,d,k⟩ := x.classes (power_cut s 2) u
  rw [Nat.cast_pow] at d
  refine ⟨t,z,d,?_⟩
  intro i
  have c : (q:ℤ) ∣ X i - x.points (q^2) i := by
    simpa using dvd_sub (v.residue i)
      (x.family.compatible q (q^2) hq h2 (dvd_pow_self q (by decide)) i)
  have b : (B:ℤ) ∣ q := by rw [←s.int_eq];exact dvd_mul_left ..
  have a : (B:ℤ) ∣ ((B^2:ℕ):ℤ) := by rw [Nat.cast_pow];exact dvd_pow_self _ (by decide)
  exact ((Int.modEq_iff_dvd.mpr (b.trans c)).symm.mul_left _).trans ((k.bad i).of_dvd a)

theorem contact2 (h : Good n D A) (s : Cut D q g B) (z : Chord n D E A R)
    (v : Hit n T q X) (k : Same B (E • X) R) :
    (B:ℤ)^2 ∣ polar X R - n*E^2 := by
  have b : (B:ℤ) ∣ q := by rw [←s.int_eq];exact dvd_mul_left ..
  have f : (B:ℤ)^2 ∣ cube R - n*E^3 := by rw [z.stop,sub_self];exact dvd_zero _
  have u : (B:ℤ)^2 ∣ cube (E • X) - n*E^3 := by
    rw [cube_scale,mul_comm n (E^3),←mul_sub]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd b 2).trans v.target) _
  have t := second_order f u (fun i => (k i).symm.dvd)
  have a : polar (R - E • X) R = cube R - E*polar X R := by simp [polar,cube];ring
  rw [a,z.stop,show n*E^3-E*polar X R=E*(-(polar X R-n*E^2)) by ring] at t
  exact dvd_neg.mp (((s.bcop z.cop).pow_left).dvd_of_dvd_mul_left
    (((s.bcop h.three).pow_left).dvd_of_dvd_mul_left t))

theorem Probe.dvd {x : Anchor n} (Z : Probe n x.D x.A) (s : Cut x.D q g B)
    (v : Hit n x.points q X) : (B:ℤ)^2 ∣ norm2 x.D (Z.read X) := by
  obtain ⟨t,z,d,k⟩ := x.exact s v
  exact norm2_dvd ((Z.specialize X d).dvd_iff.mp (contact2 x.good s (x.good.chord z) v k)) d

#print axioms contact2
#print axioms Probe.dvd

end
end ThreeCubesResearch.HA
