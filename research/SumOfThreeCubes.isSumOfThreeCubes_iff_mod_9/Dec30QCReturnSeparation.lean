import Dec30QCReturnQuartic

/-! Two distinct points on one rational tangent plane cannot agree to high precision unless the common tangent direction is large. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh
variable {n D E H F L V B m l a b c d x y z t u w : ℤ} {A P M U v W : Vec}
variable {i j k r s : ℕ}
variable {α : Weights}

theorem polar_size (s : 1000 ≤ L) (c : sz A ≤ L) (v : Vec) :
    |3*polar A v| ≤ L^2*sz v^2 := by
  have b : sz (Grad v) ≤ sz v^2 := by
    apply FX.Mesh.bound
    intro i
    rw [Grad,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (coord _ _) 2
  change |3*dot A (Grad v)| ≤ _
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 3)]
  apply (mul_le_mul_of_nonneg_left (Seven.dot_le _ _) (by decide : (0:ℤ) ≤ 3)).trans
  rw [show 3*(3*sz A*sz (Grad v))=9*sz A*sz (Grad v) by ring,sq L]
  have q : 9 ≤ L := by omega
  have := sz_nonneg A
  have := sz_nonneg (Grad v)
  gcongr

theorem Chord.gap (h : Chord n D E z A P v) (nc : ∀ x : ℤ, x^3 ≠ n)
    (a : ∀ i, A i ≠ 0) (e : dot U v=1) (s : 1000 ≤ L) (c : sz A ≤ L)
    (l : W ≠ 0) (x : polar W A=0) (y : polar W P=0) (r : IsCoprime m E) (d : m ∣ z) :
    m^2 ≤ sz W*L^478 := by
  have b := h.off (h.good nc) (MeshContact.dot_ne e)
  have g : m ∣ 3*polar A v := by
    apply r.dvd_of_dvd_mul_left
    rw [show E*(3*polar A v)= -(z*cube v) by rw [h.step];ring,dvd_neg]
    exact dvd_mul_of_dvd_left d _
  have p : |m| ≤ |3*polar A v| :=
    Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (by decide) b)) ((abs_dvd_abs _ _).mpr g)
  rw [← sq_abs m]
  apply (pow_le_pow_left₀ (abs_nonneg _) (p.trans (polar_size s c v)) 2).trans
  rw [show (L^2*sz v^2)^2=L^4*sz v^4 by ring]
  exact (mul_le_mul_of_nonneg_left (h.quartic nc a e s c l x y)
    (show 0 ≤ L^4 by positivity)).trans_eq (by ring)

theorem separation (nc : ∀ x : ℤ, x^3 ≠ n) (s : 1000 ≤ L) (c : sz A ≤ L)
    (a : ∀ i, A i ≠ 0) (dn : D ≠ 0) (en : E ≠ 0)
    (b : cube A=n*D^3) (e : cube P=n*E^3) (t : polar (D • P-E • A) A=0)
    (l : W ≠ 0) (x : polar W A=0) (y : polar W P=0)
    (ne : D • P ≠ E • A) (r : IsCoprime m E) (d : ∀ i, m ∣ (D • P-E • A) i) :
    m^2 ≤ sz W*L^478 := by
  obtain ⟨z,v,U,p,h,u⟩ := MeshSharp.primitive (sub_ne_zero.mpr ne)
  have w := Seven.dot_dvd U d
  rw [h,MeshContact.dot_scale,u,mul_one] at w
  have g : polar v A=0 := by
    rw [h,show polar (z • v) A=z*polar v A by simp [polar];ring] at t
    exact (mul_eq_zero.mp t).resolve_left p.ne'
  have q : Chord n D E z A P v :=
    ⟨b,e,g,(sub_eq_iff_eq_add.mp h).trans (add_comm _ _),dn,en,p.ne'⟩
  exact q.gap nc a u s c l x y r w

#print axioms Chord.gap
#print axioms separation

end
end Return

end ThreeCubesResearch.QC
