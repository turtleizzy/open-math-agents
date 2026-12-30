import Dec30HALocal

/-! The direction from the rational anchor to a representative reduces to a fixed quadratic line at the poles. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Splice LC
variable {X Y V W U : Vec} {t : ℤ}

theorem chord_unit (h : Good n D A) (z : D ∣ t-1) : IsCoprime D (w n D A t) := by
  have e : w n D A 1 ≡ w n D A t [ZMOD D] :=
    (w_int (δ:=disc D)).stable (Int.modEq_iff_dvd.mpr z)
  obtain ⟨k,v⟩ := ((w_one n D A).symm.trans e).dvd
  rw [sub_eq_iff_eq_add'.mp v]
  exact (h.three.neg_right.mul_right h.mass_unit).add_mul_left_right k

theorem chord_vector (n D t : ℤ) (A : Vec) :
    D • point n D A t - denom n D A t • A =
      w n D A t • ((D*t) • QuadLift.base A + (-1:ℤ) • axis n D A) := by
  ext i
  fin_cases i <;> simp only [QuadLift.point,mix,denom,QuadLift.base,axis,move,Pi.smul_apply,
    smul_eq_mul,Pi.add_apply,Pi.sub_apply] <;> norm_num <;> ring

theorem cross_same (s : Same C X Y) (V : Vec) : Same C (cross X V) (cross Y V) := by
  intro i
  have e (j k : Fin 3) := ((s j).mul_right (V k)).sub ((s k).mul_right (V j))
  fin_cases i
  · exact e 1 2
  · exact e 2 0
  · exact e 0 1

theorem chord_direction (h : Good n D A) (s : Cut D q g B) (z : D ∣ t-1)
    (k : Classes n D A g B t X) (e : U = D • X - A) (l : Fin 3) :
    (B:ℤ) ∣ D*t*cross (QuadLift.base A) U l - cross (axis n D A) U l := by
  have m : Same B (denom n D A t • U)
      (w n D A t • ((D*t) • QuadLift.base A + (-1:ℤ) • axis n D A)) := by
    rw [e,←chord_vector,smul_sub,smul_comm (denom n D A t) D]
    exact fun i => ((k.bad i).mul_left D).sub (Int.ModEq.refl _)
  have f := (cross_same m U l).dvd
  rw [cross_smul,cross_smul,cross_id,smul_zero,Pi.zero_apply,sub_zero,cross_add,
    cross_smul,cross_smul] at f
  apply (s.bcop (chord_unit h z)).dvd_of_dvd_mul_left
  simpa [sub_eq_add_neg] using f

def normCoord (n D : ℤ) (A U : Vec) (l : Fin 3) :=
  cross (axis n D A) U l ^ 2 + (-disc D)*(D*cross (QuadLift.base A) U l)^2

theorem norm_pole (h : Good n D A) (s : Cut D q g B) (z : D ∣ t-1)
    (k : Classes n D A g B t X) (e : U = D • X - A) (d : (B:ℤ) ∣ t^2-disc D) (l : Fin 3) :
    (B:ℤ) ∣ normCoord n D A U l := by
  have v := chord_direction h s z k e l
  unfold normCoord
  rw [show cross (axis n D A) U l ^ 2 + (-disc D)*(D*cross (QuadLift.base A) U l)^2 =
      (D*t*cross (QuadLift.base A) U l-cross (axis n D A) U l)*
      (-(D*t*cross (QuadLift.base A) U l+cross (axis n D A) U l))+
      (t^2-disc D)*(D*cross (QuadLift.base A) U l)^2 by ring]
  exact dvd_add (dvd_mul_of_dvd_left v _) (dvd_mul_of_dvd_left d _)

#print axioms chord_direction
#print axioms norm_pole

end
end ThreeCubesResearch.HA
