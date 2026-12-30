import Dec30NXSolidAdjust

/-! Simultaneous models at the prescribed primes and at the new primes of the first norm. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

variable {B D z u v : ℤ}

theorem nn (h : 3∣B) (g : IsCoprime u B) : ¬3∣u := by
  intro i
  have p : IsCoprime (3:ℤ) 3 := restrict g i h
  exact (Int.prime_three.coprime_iff_not_dvd.mp p) (dvd_refl _)

theorem ensure (h : B≠0) (i : 3∣B) (q : (z*u)^3 ≡ D [ZMOD B^25])
    (g : IsCoprime u B) (t : z∣B^2) : D≠0 := by
  intro w
  have j : B^25 ∣ (z*u)^3 := q.dvd_iff.mpr (by simp [w])
  have a : B^6*B ∣ B^6*u^3 := by
    rw [mul_pow] at j
    have l : z^3 ∣ B^6 := by rw [show (6:ℕ)=2*3 by rfl,pow_mul]; exact pow_dvd_pow_of_dvd t _
    rw [←pow_succ]
    exact (pow_dvd_pow _ (by decide : 6+1≤25)).trans
      (j.trans (mul_dvd_mul l (dvd_refl _)))
  have e := (mul_dvd_mul_iff_left (pow_ne_zero _ (show B≠0 from h))).mp a
  exact nn i g (Int.prime_three.dvd_of_dvd_pow (i.trans e))

theorem choose (q : (z*u)^3 ≡ D [ZMOD B^25]) (g : IsCoprime u B)
    (w : IsCoprime v B) (s : Supported v D) (l : v≠0) :
    ∃ b r : ℤ, z*u ≡ b [ZMOD B^25] ∧ IsCoprime b v ∧
      b^3 ≡ D [ZMOD B^25*v] ∧ b*r ≡ z [ZMOD B^25*v] := by
  obtain ⟨a,e⟩ := s.solve l
  have p := w.symm.pow_left (m:=25)
  obtain ⟨b,i,j⟩ := crt p (z*u) a
  have c : IsCoprime b v := by
    have h := cop_transfer (((j.pow 3).symm.trans e).symm) s.unit
    rw [show b^3=b*b^2 by ring] at h
    exact h.of_mul_left_left
  obtain ⟨r,hr⟩ := inverse (g.pow_right (n:=25))
  obtain ⟨f,hf⟩ := inverse c
  obtain ⟨t,d,a1⟩ := crt p r (f*z)
  refine ⟨b,t,i,c,merge p (((i.pow 3).symm).trans q) (((j.pow 3).symm).trans e),merge p ?_ ?_⟩
  · apply (i.symm.mul d.symm).trans
    rw [mul_assoc]
    simpa using hr.mul_left z
  apply (a1.symm.mul_left _).trans
  rw [←mul_assoc]
  simpa using hf.mul_right z

#print axioms ensure
#print axioms choose

end Solid

end ThreeCubesResearch.NX
