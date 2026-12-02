import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Euclidean division in the integral basis 1,ω with ω²+ω+1=0.
The coordinates after multiplying by the conjugate divisor are rounded
separately. Their joint norm is strictly below the squared divisor norm. -/

namespace ThreeCubesResearch.EisensteinResidual

abbrev Eis := QuadraticAlgebra ℤ (-1) (-1)
open QuadraticAlgebra

theorem norm_formula (z : Eis) : z.norm=z.re^2-z.re*z.im+z.im^2 := by
  rw [norm_def]; ring

theorem norm_nonneg (z : Eis) : 0≤z.norm := by
  rw [norm_formula]
  nlinarith [sq_nonneg (z.re-z.im),sq_nonneg z.re,sq_nonneg z.im]

theorem norm_pos {z : Eis} (h : z≠0) : 0<z.norm := by
  by_contra! bad
  rw [norm_formula] at bad
  have a : z.re=0 := by
    by_contra ne
    nlinarith [sq_nonneg (z.re-z.im),sq_nonneg z.im,sq_pos_of_ne_zero ne]
  have b : z.im=0 := by rw [a] at bad; nlinarith
  exact h (QuadraticAlgebra.ext a b)

private def size (z : Eis) := z.norm.toNat

private def quotient (a b : Eis) : Eis :=
  let prod := a*star b
  ⟨prod.re.bdiv (size b),prod.im.bdiv (size b)⟩

private theorem bounded (n : ℤ) {d : ℕ} (pos : 0<d) :
    -(d:ℤ) ≤ 2*n.bmod d ∧ 2*n.bmod d ≤ d := by
  have lo := Int.le_bmod (x:=n) pos
  have hi := Int.bmod_lt (x:=n) pos
  omega

private theorem error_norm (r s : ℤ) {d : ℕ} (pos : 0<d) :
    (⟨r.bmod d,s.bmod d⟩ : Eis).norm<(d:ℤ)^2 := by
  obtain ⟨hr,hr'⟩ := bounded r pos
  obtain ⟨hs,hs'⟩ := bounded s pos
  rw [norm_formula]
  change (r.bmod d)^2-r.bmod d*s.bmod d+(s.bmod d)^2<(d:ℤ)^2
  nlinarith [mul_nonneg (show 0≤(d:ℤ)+2*r.bmod d by omega) (show 0≤(d:ℤ)-2*r.bmod d by omega),
    mul_nonneg (show 0≤(d:ℤ)+2*s.bmod d by omega) (show 0≤(d:ℤ)-2*s.bmod d by omega),
    sq_nonneg (r.bmod d+s.bmod d),sq_pos_of_pos (show 0<(d:ℤ) by omega)]

private theorem error_eq (a b : Eis) :
    (a-b*quotient a b)*star b =
      ⟨(a*star b).re.bmod (size b),(a*star b).im.bmod (size b)⟩ := by
  rw [sub_mul,show b*quotient a b*star b=quotient a b*(b*star b) by ring,
    ←QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  have h : (size b:ℤ)=b.norm := Int.toNat_of_nonneg (norm_nonneg b)
  ext <;> simp [quotient,Int.bmod_eq_self_sub_bdiv_mul,h,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul]

private theorem division_decreases (a : Eis) {b : Eis} (hb : b≠0) :
    size (a-b*quotient a b)<size b := by
  have hp := norm_pos hb
  have h : (size b:ℤ)=b.norm := Int.toNat_of_nonneg hp.le
  have E := error_norm (a*star b).re (a*star b).im (d:=size b) (by omega)
  rw [←error_eq,map_mul,h] at E
  have hs : (star b).norm=b.norm := by simp
  rw [hs,pow_two] at E
  have H := lt_of_mul_lt_mul_right E hp.le
  dsimp [size]; omega

instance : EuclideanDomain Eis where
  quotient := quotient
  quotient_zero := by intro a; ext <;> simp [quotient,size]
  remainder a b := a-b*quotient a b
  quotient_mul_add_remainder_eq a b := by ring
  r a b := size a<size b
  r_wellFounded := (measure size).wf
  remainder_lt := division_decreases
  mul_left_not_lt a b hb := by
    have hb' := norm_pos hb
    have ha := norm_nonneg a
    have H : a.norm≤(a*b).norm := by rw [map_mul]; nlinarith [mul_nonneg ha (show 0≤b.norm-1 by omega)]
    dsimp [size]; omega

end ThreeCubesResearch.EisensteinResidual
