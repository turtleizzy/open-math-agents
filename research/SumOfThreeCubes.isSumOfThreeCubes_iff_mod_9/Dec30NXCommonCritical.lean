import Dec30NXCommonImage

/-! Moving the pair coordinate a short distance from the repeated root. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

def Ready (n p : ℤ) (k : ℕ) : Prop :=
  ∃ x z : ℤ, ¬p^3∣z ∧ ¬p^2∣(line x).norm ∧ ¬p^4∣1-2*x ∧
    z^3 ≡ n-(line x).norm [ZMOD p^k] ∧ Image (p^k) n (line x)

variable {p x n z : ℤ} {k : ℕ}

theorem critical (q : Prime p) (h : p^4∣1-2*x) :
    ¬p∣2 ∧ IsCoprime (line x).norm p ∧ ¬p^4∣1-2*(x+p^3) := by
  have i := (dvd_pow_self _ (by decide : 4≠0)).trans h
  have u : ¬p∣2 := fun d => q.not_isUnit (isUnit_of_dvd_one (by
    simpa using dvd_add i (dvd_mul_of_dvd_left d x)))
  refine ⟨u,(q.coprime_iff_not_dvd.mpr ?_).symm,?_⟩
  · intro l
    have t : p∣4*(line x).norm-3*(1-2*x)^2 :=
      dvd_sub (dvd_mul_of_dvd_right l _) (dvd_mul_of_dvd_right (dvd_pow i (by decide)) _)
    rw [line_formula,show 4*(3*x^2-3*x+1)-3*(1-2*x)^2=1 by ring] at t
    exact q.not_isUnit (isUnit_of_dvd_one t)
  intro v
  have t := dvd_sub h v
  rw [show 1-2*x-(1-2*(x+p^3))=p^3*2 by ring,show p^4=p^3*p by ring] at t
  exact u ((mul_dvd_mul_iff_left (pow_ne_zero _ q.ne_zero)).mp t)

theorem move_critical (q : Prime p) (h : p^4∣1-2*x) (b : k≠0) (e : Image (p^k) n (line x))
    (f : Toric.Local p (n-(line (x+p^3)).norm)) (r : ¬p∣n-(line (x+p^3)).norm) :
    Ready n p k := by
  obtain ⟨_,t,j⟩ := critical q h
  have c := line_cong (Int.modEq_iff_dvd.mpr (by simp : p^3∣x+p^3-x))
  obtain ⟨z,a⟩ := at_root f k
  refine ⟨x+p^3,z,pow_not ?_ (by decide),pow_not ?_ (by decide),j,a,image_close q t e c⟩
  · exact fun i => r ((a.of_dvd (dvd_pow_self _ b)).dvd_iff.mp (dvd_pow i (by decide)))
  exact q.coprime_iff_not_dvd.mp (Sync.transfer t (c.of_dvd (dvd_pow_self _ (by decide)))).symm

#print axioms move_critical

end Common

end ThreeCubesResearch.NX
