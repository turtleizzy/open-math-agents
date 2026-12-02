import FixedSourceQuarticGradient
import Mathlib.Algebra.Polynomial.Taylor

/-! Prescribe arbitrary finite precision of the residual discriminant
near a smooth point of the branch quartic, including odd valuations. -/
namespace ThreeCubesResearch.PrimeDirectionQuadraticFields
open Polynomial FixedSourceTangentQuartic

theorem prescribe (f : ℤ[X]) (p x target : ℤ) (pp : Prime p)
    (root : p∣f.eval x-target) (simple : ¬p∣f.derivative.eval x) (j : ℕ) :
    ∃v : ℤ,p∣v-x ∧ p^(j+1)∣f.eval v-target := by
  induction j with
  | zero => exact ⟨x,by simp,by simpa using root⟩
  | succ j ih =>
    obtain ⟨v,hv,h⟩ := ih
    have congr := hv.trans (sub_dvd_eval_sub v x f.derivative)
    have unit : ¬p∣f.derivative.eval v := by
      intro hd
      exact simple ((dvd_sub_right hd).mp congr)
    obtain ⟨a,b,bez⟩ := pp.coprime_iff_not_dvd.mpr unit
    obtain ⟨k,hk⟩ := h
    let t := -b*k
    obtain ⟨c,hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add v (p^(j+1)*t)
    refine ⟨v+p^(j+1)*t,?_,p^j*c*t^2+a*k,?_⟩
    · simpa only [add_sub_right_comm] using dvd_add hv
        (dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero j)) t)
    · dsimp [t] at *
      simp only [pow_succ] at *
      linear_combination -hc+hk-p^j*p*k*bez

noncomputable def slice (x y z u v w i j k : ℤ) : ℤ[X] :=
  3*quartic (Polynomial.C x) (Polynomial.C y) (Polynomial.C z)
    (Polynomial.C u+Polynomial.C i*X) (Polynomial.C v+Polynomial.C j*X)
    (Polynomial.C w+Polynomial.C k*X)

theorem slice_value (x y z u v w i j k t : ℤ) :
    (slice x y z u v w i j k).eval t=3*quartic x y z (u+i*t) (v+j*t) (w+k*t) := by
  simp [slice,quartic,A,B,FixedSourceTangentQuartic.C]

theorem slice_deriv (x y z u v w i j k : ℤ) :
    (slice x y z u v w i j k).derivative.eval 0=
    12*(i*gradient (A x y z u v w) (B x y z u v w) (C u v w) x u+
      j*gradient (A x y z u v w) (B x y z u v w) (C u v w) y v+
      k*gradient (A x y z u v w) (B x y z u v w) (C u v w) z w) := by
  let g := quartic (Polynomial.C x) (Polynomial.C y) (Polynomial.C z)
    (Polynomial.C u+Polynomial.C i*X) (Polynomial.C v+Polynomial.C j*X)
    (Polynomial.C w+Polynomial.C k*X)
  have first : g.derivative.eval 0=g.coeff 1 := by
    rw [←coeff_zero_eq_eval_zero,coeff_derivative];simp
  change ((3:ℤ[X])*g).derivative.eval 0=_
  rw [derivative_mul]
  simp only [derivative_ofNat,zero_mul,zero_add,eval_mul,eval_ofNat,first]
  linear_combination 3*partials x y z u v w i j k

theorem local_discriminant (p x y z u v w i j k target : ℤ) (pp : Prime p)
    (root : p∣3*quartic x y z u v w-target)
    (slope : ¬p∣12*(i*gradient (A x y z u v w) (B x y z u v w) (C u v w) x u+
      j*gradient (A x y z u v w) (B x y z u v w) (C u v w) y v+
      k*gradient (A x y z u v w) (B x y z u v w) (C u v w) z w)) (e : ℕ) :
    ∃t : ℤ,p∣t ∧ p^(e+1)∣3*quartic x y z (u+i*t) (v+j*t) (w+k*t)-target := by
  obtain ⟨t,pt,h⟩ := prescribe (slice x y z u v w i j k) p 0 target pp
    (by simpa only [slice_value,mul_zero,add_zero] using root)
    (by simpa only [slice_deriv] using slope) e
  exact ⟨t,by simpa using pt,by simpa only [slice_value] using h⟩

#print axioms smooth_away_six
#print axioms prescribe
#print axioms local_discriminant
end ThreeCubesResearch.PrimeDirectionQuadraticFields
