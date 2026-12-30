import Dec30QCReturnAssemble

/-! A long interval with a single primitive normal recovers an exact rational point tangent to its affine observation. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

structure Center (n t : ℤ) (W A : Vec) (D : ℤ) : Prop where
  dn : D ≠ 0
  red : Axes.Reduced D A
  level : cube A=n*D^3
  nz : ∀ i, A i ≠ 0
  plane : dot W A=D*t
  direction : ∃ x, x ∣ n ∧ Grad A=x • W

theorem direction (nn : n ≠ 0) (tn : t ≠ 0) (dn : D ≠ 0) (d : Axes.Reduced D A)
    (h : cube A=n*D^3) (u : dot R W=1) (s : Simple W)
    (e : ∀ i, n*D^2*W i=t*A i^2) : (∀ i, A i ≠ 0) ∧ ∃ x, x ∣ n ∧ Grad A=x • W := by
  have nz (i : Fin 3) : A i ≠ 0 := by
    intro y
    exact mul_ne_zero (mul_ne_zero nn (pow_ne_zero 2 dn)) (s.nz i) (by simpa [y] using e i)
  have z : t • Grad A=(n*D^2) • W := funext (fun i => (e i).symm)
  have g := congrArg (dot R) z
  rw [MeshContact.dot_scale,MeshContact.dot_scale,u,mul_one] at g
  have w : Grad A=dot R (Grad A) • W := by
    ext i
    apply mul_left_cancel₀ tn
    rw [Pi.smul_apply,smul_eq_mul,← mul_assoc,g]
    exact (e i).symm
  obtain ⟨V,v⟩ := Patch.normal d h (nz 0)
  rw [w,MeshContact.dot_scale] at v
  exact ⟨nz,_,⟨dot V W,v.symm⟩,w⟩

theorem Slope.recover (s : Slope n t p i h W U) (y : 0 < h) (k : 60*h+j ≤ i)
    (b : 250*h < j) : ∃ A D, Center n t W A D ∧ Raw p j (60*h) U A D := by
  obtain ⟨A,D,r⟩ := s.raw y (by omega)
  obtain ⟨P,E,m,d⟩ := r.reduce k
  have e : cube U ≡ n [ZMOD (p:ℤ)^j] := s.level.of_dvd (pow_dvd_pow _ (by omega))
  have u : h ≤ 60*h := by omega
  have l := m.level (s.hn.mono u) e (by omega)
  have g := m.grad (s.hw.mono u) (s.hn.mono u) (s.ht.mono u)
    (s.match_grad.down (by omega)) (by omega)
  obtain ⟨R,y0⟩ := s.unit
  obtain ⟨z,w⟩ := direction s.nn (s.tn (by omega)) m.nz d l y0 s.simple g
  exact ⟨P,E,⟨m.nz,d,l,z,m.linear (s.hw.mono u) (s.ht.mono u) s.plane (by omega),w⟩,m⟩

#print axioms direction
#print axioms Slope.recover

end
end Return

end ThreeCubesResearch.QC
