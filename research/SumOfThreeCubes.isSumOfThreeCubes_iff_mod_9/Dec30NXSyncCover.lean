import Dec30NXSyncDatum

/-! The final face is one, and the cube root is prescribed at the target modulus. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {n K D t d m a v : ℤ} {A : Eis}

theorem face_eq (t z u d : ℤ) (A : Eis) :
    EqE t 1 (face t z u d A) := by
  have b : EqE t 0 ⟨t,-t⟩ := by
    constructor
    · exact (Int.modEq_zero_iff_dvd.mpr (dvd_refl t)).symm
    · exact (Int.modEq_zero_iff_dvd.mpr (dvd_neg.mpr (dvd_refl t))).symm
  simpa [face] using (EqE.refl t 1).sub (b.mul_right ((⟨z+u,d⟩:Eis)*A))

theorem large' (w H : ℤ) (e : (v+d)*v=K*t*A.re) (f : w=K*t*A.im)
    (s : n=K+(v+d)^3+v^3-3*(v+d)^2*v+3*d*w) (p : 1≤v) (q : 1≤v+d)
    (i : 2*K*d+2*K^2+2*|K| * H<v) (r : t∣v) :
    ∃ X : Eis, ∃ z : ℤ, EqE t 1 X ∧ d ≡ z [ZMOD t] ∧ z^3+K*X.norm=n ∧ H < |z| := by
  let z := v+d+v-3*K*t^2*A.norm
  refine ⟨_,z,face_eq t z (v+d) (v+d-v) A,?_,face_identity e f rfl (by simpa using s),?_⟩
  · have a := (Int.modEq_zero_iff_dvd.mpr r).symm
    have b := ((Int.modEq_zero_iff_dvd.mpr (dvd_refl t)).symm.pow 2).mul_left (3*K)
    simpa [z] using ((a.add_right d).add a).sub (b.mul_right A.norm)
  by_contra! l
  have b := estimate e p q
  have a : |K*z|≤|K| * H := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left l (abs_nonneg _)
  unfold z at a
  linarith [(neg_le_abs _).trans a]

theorem supply' (nd : D=n-K) (cm : IsCoprime a m) (nz : m≠0)
    (na : a≠0) (da : a∣d) (q : d^3 ≡ D [ZMOD m]) (s : Supported a D)
    (l : 3*d*(K*t)∣m*a) (j : K*t∣m) (H : ℤ) :
    ∃ X : Eis, ∃ z : ℤ, EqE t 1 X ∧ d ≡ z [ZMOD t] ∧ z^3+K*X.norm=n ∧ H < |z| := by
  obtain ⟨r,e⟩ := s.solve na
  obtain ⟨v,u,w,g⟩ := arbitrarily cm.symm nz na 0 (-r)
    (max (max 0 (-d)) (2*K*d+2*K^2+2*|K| * H))
  have l1 : m∣D+v^3+d*(3*v^2-d^2) := by
    rw [←Int.modEq_zero_iff_dvd]
    have l' := ((q.symm.add (u.symm.pow 3)).add
      ((((u.symm.pow 2).mul_left 3).sub_right (d^2)).mul_left d))
    exact l'.trans (by ring_nf <;> exact Int.ModEq.refl _)
  have l2 : a∣D+v^3+d*(3*v^2-d^2) := by
    rw [←Int.modEq_zero_iff_dvd]
    have l' := (e.symm.add (w.symm.pow 3)).add
      ((Int.modEq_zero_iff_dvd.mpr da).mul_right (3*v^2-d^2))
    exact l'.trans (by ring_nf <;> exact Int.ModEq.refl _)
  obtain ⟨y,b⟩ := l.trans (cm.symm.mul_dvd l1 l2)
  obtain ⟨x,f⟩ := j.trans (dvd_mul_of_dvd_right (show m∣v by simpa using u.dvd) (v+d))
  have c : n=K+(v+d)^3+v^3-3*(v+d)^2*v+3*d*(K*t*y) := by
    linear_combination b-nd
  exact large' (A:=⟨x,y⟩) (K*t*y) H f rfl c (by omega) (by omega) (by omega)
    ((dvd_mul_left t K).trans (j.trans (by simpa using u.dvd)))

#print axioms supply'

end Sync

end ThreeCubesResearch.NX
