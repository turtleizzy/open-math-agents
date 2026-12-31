import Dec31ACCubic
import Dec31ACThree

/-! The singular point on a line is determined at a composite modulus up to a square. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

/-- Coordinates of a residue class on an affine line, with a vanishing directional derivative. -/
structure Along (n : ℤ) (P : Vec → ℤ → Prop) (V N : Vec) (i : Fin 3) : Prop where
  nz : N i ≠ 0
  along : ∀ m X, Fit n P m X → ∀ j, (m:ℤ) ∣ V j + X i*N j - N i*X j
  polarZero : ∀ m X, Fit n P m X → (m:ℤ) ∣ polar N X

theorem Along.root (w : Along n P V N i) (f : Fit n P m X) :
    Root m (cube N) (3*polar V N) (3*polar N V) (cube V-n*N i^3) (X i) := by
  let Y := V + X i • N
  have d : ∀ j, (m:ℤ) ∣ Y j - N i*X j := w.along m X f
  have z : (m:ℤ) ∣ cube Y-cube (N i • X) := cube_congr d
  rw [Stride.cube_scale] at z
  constructor
  · convert dvd_add z (dvd_mul_of_dvd_right f.level (N i^3)) using 1 <;> try rfl
    simp only [Y,cube,polar,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have u := dvd_add (polar_change d N) (dvd_mul_of_dvd_right (w.polarZero m X f) (N i^2))
  rw [sub_add_cancel] at u
  convert dvd_mul_of_dvd_right u 3 using 1 <;> try rfl
  simp only [Y,cube,polar,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem no_line (hn : ¬Represented n) (z : N i ≠ 0)
    (a : cube N = 0) (b : 3*polar V N = 0)
    (c : 3*polar N V = 0) (d : cube V-n*N i^3 = 0) : False := by
  have g : polar V N=0 := (mul_eq_zero.mp b).resolve_left (by decide)
  have h : polar N V=0 := (mul_eq_zero.mp c).resolve_left (by decide)
  have e := Block.coordinate (M:=0) (l:=1) (V:=N) (U:=V)
    (by simp [h]) (by simp [g]) (by simp [a]) i
  apply mul_ne_zero (Block.coeff_ne hn z (sub_eq_zero.mp d) i) (pow_ne_zero 5 z)
  simpa using e

theorem Bnd.polar (h : 2 ≤ R) (p : Bnd R 6 V) (q : Bnd R 6 N) :
    Cost R 20 (Stride.polar V N) :=
  Bnd.dot (B:=fun i => N i^2) (l:=6*2) h p (fun i => (q i).pow 2)

theorem Bnd.cube (h : 2 ≤ R) (p : Bnd R 6 V) : Cost R 20 (Stride.cube V) := by
  rw [show Stride.cube V = Stride.polar V V by unfold Stride.polar Stride.cube;ring]
  exact p.polar h p

theorem Along.parameter (w : Along n P V N i) (h : Large R n P) (hn : ¬ Represented n)
    (v : Bnd R 6 V) (q : Bnd R 6 N) :
    ∃ u v, v ≠ 0 ∧ Cost R 60 u ∧ Cost R 60 v ∧
      ∀ m X, Fit n P m X → (m:ℤ) ∣ (u-v*X i)^2 := by
  have t : Cost R 1 3 := single (by norm_num;have := h.big;omega)
  exact cubic_reader h ((q.cube h.two).raise h.two (by decide))
    ((t.mul (v.polar h.two q)).raise h.two (by decide))
    ((t.mul (q.polar h.two v)).raise h.two (by decide))
    (((v.cube h.two).minus (h.level.mul ((q i).pow 3)) h.two).raise h.two (by decide))
    (fun _ _ f => w.root f) (no_line hn w.nz)

#print axioms Along.parameter

end
end ThreeCubesResearch.AC
