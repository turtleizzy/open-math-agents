import Dec29QuadLiftChord

/-! Evaluate the two conjugate line parameters modulo the denominator. -/
namespace ThreeCubesResearch.QuadLift

open Stride Splice

def Same (m : ℤ) (X Y : Vec) := ∀ i, X i ≡ Y i [ZMOD m]

variable {n D t : ℤ} {A B U V : Vec}

theorem polar_mod (p : Same D A B) (q : Same D U V) :
    polar A U ≡ polar B V [ZMOD D] :=
  (((p 0).mul ((q 0).pow 2)).add ((p 1).mul ((q 1).pow 2))).add ((p 2).mul ((q 2).pow 2))

theorem cube_mod (q : Same D U V) : cube U ≡ cube V [ZMOD D] :=
  (((q 0).pow 3).add ((q 1).pow 3)).add ((q 2).pow 3)

theorem move_mod (n D t : ℤ) (A : Vec) : Same D (move n D A t) (t • base A) := by
  intro i
  fin_cases i
  · change n*D^2+t*A 1^2 ≡ t*A 1^2 [ZMOD D]
    exact Int.modEq_iff_dvd.mpr ⟨-n*D,by ring⟩
  · exact Int.ModEq.refl _
  · change (0:ℤ) ≡ t*0 [ZMOD D]
    simp

theorem point_mod (n D : ℤ) (A : Vec) (s : t^2=1) :
    Same D (point n D A t)
      (mix (t*cube (base A)-n*(A 0^2)^3) (-3*mass A*t) A (base A)) := by
  have m := move_mod n D t A
  have u := cube_mod m
  rw [cube_scale,pow_succ t 2,s,one_mul] at u
  have v := polar_mod (A:=A) (B:=A) (fun _ => Int.ModEq.refl _) m
  rw [polar_scale,s,one_mul] at v
  have z : n*D*(A 0^2)^2 ≡ 0 [ZMOD D] := Int.modEq_iff_dvd.mpr ⟨-n*(A 0^2)^2,by ring⟩
  have e : w n D A t ≡ -3*mass A [ZMOD D] := by
    have k := v.sub z
    rw [sub_zero] at k
    exact k.mul_left _
  have r : f n D A t ≡ t*cube (base A)-n*(A 0^2)^3 [ZMOD D] :=
    u.sub (Int.ModEq.refl _)
  intro i
  have g := (r.mul_right (A i)).add (e.mul (m i))
  rw [Pi.smul_apply,smul_eq_mul,←mul_assoc (-3*mass A) t] at g
  exact g

theorem axis_mod (n D : ℤ) (A : Vec) : Same D (axis n D A) (A 0^2 • A) := by
  intro i
  fin_cases i
  · change A 0^2*A 0-n*D^3 ≡ A 0^2*A 0 [ZMOD D]
    exact Int.modEq_iff_dvd.mpr ⟨n*D^2,by ring⟩
  · change A 0^2*A 1-0 ≡ A 0^2*A 1 [ZMOD D]
    simp
  · change A 0^2*A 2-0 ≡ A 0^2*A 2 [ZMOD D]
    simp

#print axioms point_mod
#print axioms axis_mod

end ThreeCubesResearch.QuadLift
