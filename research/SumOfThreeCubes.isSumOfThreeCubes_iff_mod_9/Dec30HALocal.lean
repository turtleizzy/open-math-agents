import Dec30HAPlane

/-! Congruences and tangent displacements for any representative satisfying the squared cubic congruence. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Splice LC
variable {X Y V W U : Vec} {t : ℤ}

theorem Anchor.classes (x : Anchor n) (s : Cut x.D q g B) (u : Hit n x.points q X) :
    ∃ t, x.D ∣ t-1 ∧ (B:ℤ) ∣ t^2-disc x.D ∧ Classes n x.D x.A g B t X := by
  have hq : 0 < q := s.eq ▸ Nat.mul_pos s.gp s.bp
  obtain ⟨a,b,t,c,z,d,k,_⟩ := x.family.data q hq
  have eb := (part_eq c).symm.trans (part_eq s)
  subst b
  have ea := Nat.eq_of_mul_eq_mul_right s.bp (c.eq.trans s.eq.symm)
  subst a
  have shift (r : ℕ) (l : (r:ℤ) ∣ q) (E : ℤ) : Same r (E • X) (E • x.points q) := by
    intro i
    exact ((Int.modEq_iff_dvd.mpr (l.trans (u.residue i))).symm.mul_left E)
  refine ⟨t,z,d,fun i => ?_,fun i => ?_⟩
  · exact (shift g (s.int_eq ▸ dvd_mul_right ..) _ i).trans (k.good i)
  exact (shift B (s.int_eq ▸ dvd_mul_left ..) _ i).trans (k.bad i)

theorem hit_displacement (hq : 0 < q) (u : Hit n T q X) (v : Hit n T q Y) (ne : X ≠ Y) :
    ∃ V : Vec, V ≠ 0 ∧ (q:ℤ) • V = Y-X ∧ (q:ℤ) ∣ 3*polar V X := by
  have c (i) : (q:ℤ) ∣ Y i-X i := by simpa using dvd_sub (v.residue i) (u.residue i)
  choose V e using c
  have k : (q:ℤ) • V = Y-X := funext fun i => (e i).symm
  refine ⟨V,?_,k,?_⟩
  · intro z
    rw [z,smul_zero] at k
    exact ne (sub_eq_zero.mp k.symm).symm
  apply (hit_move hq u.target V).mp
  rw [k,add_sub_cancel]
  exact v.target

theorem polar_transfer (s : Same C (D • X) A) (v : C ∣ 3*polar V X) :
    C ∣ 3*polar V A := by
  have e := polar_mod (A:=V) (B:=V) (fun _ => Int.ModEq.refl _) s
  rw [polar_scale] at e
  have z := dvd_add (e.mul_left 3).dvd
    (show C ∣ 3*(D^2*polar V X) by rw [mul_left_comm];exact dvd_mul_of_dvd_right v _)
  rwa [sub_add_cancel] at z

theorem polar_size (A V : Vec) : |3*polar V A| ≤ 9*sz A^2*sz V := by
  have r (i : Fin 3) : |V i*(A i)^2| ≤ sz V*sz A^2 := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul (coord _ _) (pow_le_pow_left₀ (abs_nonneg _) (coord _ _) _)
      (by positivity) (sz_nonneg _)
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<3)]
  unfold polar
  linarith only [r 0,r 1,r 2,abs_add_le (V 0*(A 0)^2) (V 1*(A 1)^2),
    abs_add_le (V 0*(A 0)^2 + V 1*(A 1)^2) (V 2*(A 2)^2)]

#print axioms Anchor.classes
#print axioms hit_displacement
#print axioms polar_transfer
#print axioms polar_size

end
end ThreeCubesResearch.HA
