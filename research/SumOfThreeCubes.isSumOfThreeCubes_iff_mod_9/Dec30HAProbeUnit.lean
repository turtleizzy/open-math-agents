import Dec30HAProbe

/-! A hit involving even one pole has a nonzero affine reading. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Splice LC
variable {X Y U V R : Vec} {t : ℤ}

theorem pole_prime (s : Cut D q g B) (l : 1 < B) : ∃ p : ℕ,p.Prime ∧ (p:ℤ) ∣ D ∧ (p:ℤ) ∣ B := by
  obtain ⟨p,h,u⟩ := Nat.exists_prime_and_dvd l.ne'
  obtain ⟨k,e⟩ := s.power
  rw [Int.natCast_dvd,Int.natAbs_pow] at e
  exact ⟨p,h,Int.natCast_dvd.mpr (h.dvd_of_dvd_pow (u.trans e)),Int.natCast_dvd_natCast.mpr u⟩

theorem first_residue (s : Cut D q g B) (k : Classes n D A g B t X) (z : D ∣ t-1)
    (l : 1 < B) : ∃ p : ℕ,p.Prime ∧ (p:ℤ) ∣ D ∧
      Same p (denom n D A 1 • X) (point n D A 1) := by
  obtain ⟨p,h,u,v⟩ := pole_prime s l
  have w : 1 ≡ t [ZMOD p] := Int.modEq_iff_dvd.mpr (u.trans z)
  refine ⟨p,h,u,?_⟩
  intro i
  have f := (denom_int (δ:=disc D) (n:=n) (D:=D) (A:=A)).stable w
  have d := (point_int (δ:=disc D) (n:=n) (D:=D) (A:=A) i).stable w
  exact (f.mul_right (X i)).trans (((k.bad i).of_dvd v).trans d.symm)

theorem Probe.nonzero (Z : Probe n D A) (h : Good n D A) (s : Cut D q g B)
    (k : Classes n D A g B t X) (z : D ∣ t-1) (l : 1 < B) :
    Z.read X ≠ 0 := by
  intro bad
  obtain ⟨p,hp,d,m⟩ := first_residue s k z l
  have e (u : ℤ) (sq : u^2=1) :
      (p:ℤ) ∣ polar (point n D A 1) (point n D A u) - n*denom n D A 1*denom n D A u^2 := by
    have r : (p:ℤ) ∣ u^2-disc D := by rw [sq,disc,sub_sub_cancel];exact d.trans (dvd_pow_self _ (by decide))
    have v := Z.specialize X r
    rw [bad] at v
    have w : (p:ℤ) ∣ polar X (point n D A u)-n*denom n D A u^2 := by
      apply v.dvd_iff.mpr
      simp
    have j := polar_mod m (U:=point n D A u) (V:=point n D A u) (fun _ => Int.ModEq.refl _)
    have g : polar (denom n D A 1 • X) (point n D A u) =
        denom n D A 1 * polar X (point n D A u) := by simp [polar];ring
    rw [g] at j
    rw [show polar (point n D A 1) (point n D A u) - n*denom n D A 1*denom n D A u^2 =
        (polar (point n D A 1) (point n D A u) - denom n D A 1 * polar X (point n D A u))+
        denom n D A 1 * (polar X (point n D A u)-n*denom n D A u^2) by ring]
    exact dvd_add j.dvd (dvd_mul_of_dvd_right w _)
  have f : (p:ℤ) ∣ residueDiff n D A := by
    unfold residueDiff
    have c := dvd_sub (e 1 (by decide)) (e (-1) (by decide))
    rw [mul_sub,←sub_sub_sub_comm]
    exact c
  exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp) : Prime (p:ℤ)).not_isUnit
    ((diff_unit h).isUnit_of_dvd' d f)

theorem Probe.pos {x : Anchor n} (z : Probe n x.D x.A) (s : Cut x.D q g B)
    (v : Hit n x.points q X) (l : 1 < B) : 0 < norm2 x.D (z.read X) := by
  obtain ⟨_,r,_,k⟩ := x.classes s v
  exact norm2_pos x.good (z.nonzero x.good s k r l)

#print axioms Probe.nonzero
#print axioms Probe.pos

end
end ThreeCubesResearch.HA
