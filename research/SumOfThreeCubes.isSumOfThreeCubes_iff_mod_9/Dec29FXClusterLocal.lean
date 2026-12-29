import Dec29FXClusterJets
import Mathlib.Algebra.Polynomial.Div

/-! The local determinant criterion in Dec29FXCluster.md at finite
precision. After centering x₁, the Taylor expansion is a polynomial
of the form h₀ + h₁ x + x² Q(x) where Q(0) is a unit. -/

namespace ThreeCubesResearch.FX.Cluster
open Stride Polynomial
variable {p : ℤ}

def sample (P D a b x u v : ℤ) (Q : ℤ[X]) : Vec :=
  ![1,D*x+P*u,a+b*x+x^2*Q.eval x+P*v]

theorem second_diff (Q : ℤ[X]) (hq : ¬p ∣ Q.eval 0)
    {x y : ℤ} (hx : p ∣ x) (hy : p ∣ y) :
    ∃ r : ℤ, (¬p ∣ r) ∧ y*Q.eval y-x*Q.eval x=(y-x)*r := by
  obtain ⟨d,hd⟩ := sub_dvd_eval_sub y x Q
  refine ⟨Q.eval y+x*d,?_,?_⟩
  · have hyQ := sub_dvd_eval_sub y 0 Q
    rw [sub_zero] at hyQ
    intro h
    have hh := (dvd_add_left (dvd_mul_of_dvd_left hx d)).mp h
    have h' := dvd_sub hh (hy.trans hyQ)
    rw [sub_sub_cancel] at h'
    exact hq h'
  · linear_combination x*hd

theorem sample_det (P D a b x y u v u' v' u'' v'' r : ℤ) (Q : ℤ[X])
    (hr : y*Q.eval y-x*Q.eval x=(y-x)*r) :
    det (sample P D a b 0 u v Q) (sample P D a b x u' v' Q)
        (sample P D a b y u'' v'' Q) =
    D*x*y*(y-x)*r +
      (P*x*(D*(v''-v)-(u''-u)*(b+x*Q.eval x))
       + P*y*((u'-u)*(b+y*Q.eval y)-D*(v'-v))
       + P^2*((u'-u)*(v''-v)-(u''-u)*(v'-v))) := by
  simp only [sample,det,cross,dot,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination D*x*y*hr

theorem leading_nonzero (hp : Prime p) (n : ℕ) {u v : ℤ}
    (hu : ¬p ∣ u) (hv : p^(n+1) ∣ v) : p^n*u+v ≠ 0 := by
  obtain ⟨z,hz⟩ := hv
  intro h
  apply hu
  use -z
  apply mul_left_cancel₀ (pow_ne_zero n hp.ne_zero)
  rw [hz,pow_succ] at h
  linear_combination h

theorem sample_nonzero (hp : Prime p) (Q : ℤ[X]) (hq : ¬p ∣ Q.eval 0)
    {D x y d s t z : ℤ} (hx : p ∣ x) (hy : p ∣ y)
    {h i j k e : ℕ}
    (hD : D=p^h*d) (hd : ¬p ∣ d)
    (hi : x=p^i*s) (hs : ¬p ∣ s)
    (hj : y=p^j*t) (ht : ¬p ∣ t)
    (hk : y-x=p^k*z) (hz : ¬p ∣ z)
    (ie : i < e-h/2) (je : j < e-h/2) (ke : k < e-h/2)
    (a b u v u' v' u'' v'' : ℤ) :
    det (sample (p^(2*e)) D a b 0 u v Q)
        (sample (p^(2*e)) D a b x u' v' Q)
        (sample (p^(2*e)) D a b y u'' v'' Q) ≠ 0 := by
  obtain ⟨r,hu,hr⟩ := second_diff Q hq hx hy
  have hlead : D*x*y*(y-x)*r=p^(h+i+j+k)*(d*s*t*z*r) := by
    rw [hk,hD,hi,hj,← mul_assoc,pow_add,pow_add,pow_add]
    ring
  rw [sample_det _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr,hlead]
  apply leading_nonzero hp
  · simp only [hp.dvd_mul,hd,hs,ht,hz,hu,or_self,not_false_eq_true]
  apply dvd_add
  · apply dvd_add
    · apply dvd_mul_of_dvd_left
      rw [hi,← mul_assoc,← pow_add]
      exact (pow_dvd_pow p (by omega : h+i+j+k+1 ≤ 2*e+i)).trans (dvd_mul_right ..)
    · apply dvd_mul_of_dvd_left
      rw [hj,← mul_assoc,← pow_add]
      exact (pow_dvd_pow p (by omega : h+i+j+k+1 ≤ 2*e+j)).trans (dvd_mul_right ..)
  · apply dvd_mul_of_dvd_left
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega)

#print axioms second_diff
#print axioms sample_det
#print axioms sample_nonzero

end ThreeCubesResearch.FX.Cluster
