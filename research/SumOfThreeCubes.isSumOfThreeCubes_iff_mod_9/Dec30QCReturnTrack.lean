import Dec30QCReturnEarly

/-! Parallel transport of the primitive projective gradient modulo prime powers, including primes dividing the level. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem Near.crossL (e : Near p i A P) (V : Vec) : Near p i (Stride.cross A V) (Stride.cross P V) := by
  intro r
  have g (j k : Fin 3) := ((e j).mul_right (V k)).sub ((e k).mul_right (V j))
  fin_cases r
  · exact g 1 2
  · exact g 2 0
  · exact g 0 1

theorem Near.minus (e : Near p i (A-P) 0) : Near p i A P := by
  apply Near.of_dvd
  intro k
  simpa using e.dvd k

def Track (p i : ℕ) (W U : Vec) := Near p i (cross W (Grad U)) 0

theorem Track.transfer (d : Track p i W U) (e : Near p j V U) (s : j ≤ i) :
    Track p j W V := (e.grad.cross W).trans (Near.down d s)

theorem Track.swap (d : Track p i W U) (V : Vec) :
    Near p i (dot W V • Grad U) (dot (Grad U) V • W) := by
  have e := Near.crossL d V
  rw [MeshContact.cross_nested,show cross 0 V=0 by ext i;fin_cases i <;> simp [cross]] at e
  exact e.minus

theorem Track.mult (d : Track p i W U) (u : dot R W=1) :
    Near p i (Grad U) (dot (Grad U) R • W) := by
  have e := d.swap R
  rw [show dot W R=dot R W by unfold dot;ring,u,one_smul] at e
  exact e

theorem Track.match_grad (d : Track p i W U) (z : cube U ≡ n [ZMOD (p:ℤ)^i]) :
    Near p i (n • W) (dot W U • Grad U) := by
  have e := (d.swap U).symm
  rw [show dot (Grad U) U=cube U by simp [dot,Grad,cube];ring] at e
  exact Near.trans (A:=n • W) (P:=cube U • W) (fun j => z.symm.mul_right (W j)) e

theorem Track.parallel (d : Track p i W U) (z : cube U ≡ n [ZMOD (p:ℤ)^i]) :
    Seven.parallel (p^i) (n • W) U := by
  refine ⟨dot W U,fun j => ?_⟩
  rw [Nat.cast_pow]
  exact (d.match_grad z).dvd j

theorem Track.div (d : Track p i W U) (e : dot R W=1) (v0 : Seven.parallel (p^i) v U) :
    ∀ j, (p:ℤ)^i ∣ cross W v j := by
  obtain ⟨x,h⟩ := v0
  have m : Near p i v (x • Grad U) :=
    Near.of_dvd (fun j => by rw [← Nat.cast_pow]; exact h j)
  have w := (m.trans ((d.mult e).scale x)).cross W
  rw [smul_smul,show ∀ a : ℤ, cross W (a • W)=0 from fun a => by
    ext i;fin_cases i <;> simp [cross] <;> ring] at w
  intro j
  simpa using w.dvd j

#print axioms Track.parallel
#print axioms Track.div

end
end Return

end ThreeCubesResearch.QC
