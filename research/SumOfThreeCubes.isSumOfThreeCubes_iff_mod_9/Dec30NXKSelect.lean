import Dec30NXKLift
import Dec30NXDuoLift

/-! No specialization of the primitive chart at a unit parameter gives three equal product residues modulo nine. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace Klein

variable {x y z : ℤ[X]} {w : ℤ}

theorem sum_test (e : phi x y z=3*X^3) (h : (red z).eval 0≠0)
    (hx : ¬3 ∣ x.eval w) : ¬9 ∣ x.eval w+y.eval w+z.eval w-3*x.eval w := by
  have xn : red x≠0 := by
    intro r
    apply hx
    rw [←show ((3:ℕ):ℤ)=3 by decide,←ZMod.intCast_zmod_eq_zero_iff_dvd,←eval_red,r,eval_zero]
  obtain ⟨p,q,i,j,k,a,b,c,d⟩ := parameter e h xn
  intro r
  have l : x.eval w=U (p.eval w) (q.eval w)+3*i.eval w := by simp [a,U]
  have m : y.eval w=V (p.eval w) (q.eval w)+3*j.eval w := by simp [b,V]
  have n : z.eval w=W (p.eval w) (q.eval w)+3*k.eval w := by simp [c,W]
  obtain ⟨f,g⟩ := values l m n r
  apply obstruct _ _ _ _ _ (w:F) d
  · rw [eval_red,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact f
  rw [←map_add,←map_add,eval_red,ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using g

set_option synthInstance.maxHeartbeats 600000 in
set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 16000 in
theorem nine_test : ∀ x y z : ZMod 9,
    3*phi x y z=0 → phi x y z≠0 →
    x*y^2=y*z^2 → y*z^2=z*x^2 →
    3*x≠0 ∧ x+y+z=3*x := by decide +kernel

theorem cube_cast {a : ℤ} (h : Toric.ModCube 9 a) :
    (a:ZMod 9)^3=(a:ZMod 9) := by
  obtain ⟨v,f⟩ := h
  have e : ((a-v^3:ℤ):ZMod 9)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr f
  push_cast at e
  rw [sub_eq_zero.mp e]
  exact (show ∀ t : ZMod 9, (t^3)^3=t^3 by decide) _

theorem forbidden (e : phi x y z=3*X^3) (h : (red z).eval 0≠0) (hw : ¬3 ∣ w)
    (i : (9:ℤ) ∣ x.eval w*y.eval w^2 - y.eval w*z.eval w^2)
    (j : (9:ℤ) ∣ y.eval w*z.eval w^2 - z.eval w*x.eval w^2) : False := by
  have g : phi (x.eval w) (y.eval w) (z.eval w)=3*w^3 := by
    have u := congrArg (fun p : ℤ[X] => p.eval w) e
    unfold phi at u ⊢
    simpa using u
  have a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr i
  have b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr j
  push_cast at a b
  have m : phi ((x.eval w:ℤ):ZMod 9) (y.eval w:ℤ) (z.eval w:ℤ)=3*(w:ZMod 9)^3 := by
    unfold phi at g ⊢
    have gg := congrArg (fun x : ℤ => (x:ZMod 9)) g
    push_cast at gg
    exact gg
  have r : (3:ZMod 9)*w^3≠0 := by
    intro l
    have v : (9:ℤ) ∣ 3*w^3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast;exact l)
    have u : (3:ℤ) ∣ w^3 := by
      obtain ⟨t,h⟩ := v
      exact ⟨t,by omega⟩
    exact hw ((show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow u)
  obtain ⟨i,j⟩ := nine_test _ _ _ (by rw [m,←mul_assoc,show (3:ZMod 9)*3=0 by decide,zero_mul])
    (by rw [m];exact r) (sub_eq_zero.mp a) (sub_eq_zero.mp b)
  apply sum_test (w:=w) e h
  · rintro ⟨t,ht⟩
    apply i
    rw [ht]
    push_cast
    rw [←mul_assoc,show (3:ZMod 9)*3=0 by decide,zero_mul]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
  push_cast
  exact sub_eq_zero.mpr j

#print axioms sum_test
#print axioms forbidden
end Klein

end ThreeCubesResearch.NX
