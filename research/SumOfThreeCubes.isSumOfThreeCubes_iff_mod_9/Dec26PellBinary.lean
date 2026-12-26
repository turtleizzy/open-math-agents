import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Homogeneous substitution, keeping track of the pole at infinity,
the coprimality of the denominator, and the differential. -/
namespace ThreeCubesResearch.PellReturn
open Polynomial

variable {K : Type*} [Field K] {u v p q : K[X]} {m n : ℕ}

noncomputable def binary (u v : K[X]) (n : ℕ) (p : K[X]) : K[X] :=
  MvPolynomial.aeval ![u,v] (p.homogenize n)

theorem binary_add (p q : K[X]) :
    binary u v n (p+q) = binary u v n p + binary u v n q := by
  rw [binary,homogenize_add,map_add]
  rfl

theorem binary_mul (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    binary u v (m+n) (p*q) = binary u v m p * binary u v n q := by
  rw [binary,homogenize_mul p q hp hq,map_mul]
  rfl

theorem binary_C (a : K) : binary u v n (C a) = C a * v^n := by
  simp [binary,homogenize_C,algebraMap_eq]

theorem binary_one : binary u v n 1 = v^n := by
  simp [binary,homogenize_one]

theorem binary_X : binary u v 1 X = u := by
  simp [binary,homogenize_X]

theorem binary_step (h : p.natDegree ≤ n) :
    binary u v (n+1) p = binary u v n p * v := by
  simpa [binary_one] using binary_mul (u:=u) (v:=v) h (show (1:K[X]).natDegree ≤ 1 by simp)

theorem binary_X_mul (h : p.natDegree ≤ n) :
    binary u v (n+1) (X*p) = u * binary u v n p := by
  rw [Nat.add_comm n, binary_mul (show (X:K[X]).natDegree ≤ 1 by simp) h,binary_X]

theorem binary_horner (h : p.natDegree ≤ n+1) :
    binary u v (n+1) p = u * binary u v n p.divX + C (p.coeff 0) * v^(n+1) := by
  have hd : p.divX.natDegree ≤ n := by rw [natDegree_divX_eq_natDegree_tsub_one]; omega
  conv_lhs => rw [←X_mul_divX_add p,binary_add,binary_X_mul hd,binary_C]

theorem binary_full (hp : p.natDegree=n) (hpn : p ≠ 0)
    (hd : v.natDegree < u.natDegree) (hc : IsCoprime u v) :
    (binary u v n p).natDegree = n*u.natDegree ∧
    IsCoprime (binary u v n p) v ∧ binary u v n p ≠ 0 := by
  have hu : u ≠ 0 := by intro e; simp [e] at hd
  induction n generalizing p with
  | zero =>
    have he := eq_C_of_natDegree_eq_zero hp
    have hunit : IsUnit p := by
      rw [he] at hpn ⊢
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hpn))
    have hb : binary u v 0 p=p := by
      conv_lhs => rw [he,binary_C,pow_zero,mul_one]
      exact he.symm
    rw [hb]
    obtain ⟨a,ha⟩ := hunit.exists_left_inv
    exact ⟨by simp [hp],⟨a,0,by rw [ha,zero_mul,add_zero]⟩,hpn⟩
  | succ n ih =>
    have hdx : p.divX.natDegree=n := by rw [natDegree_divX_eq_natDegree_tsub_one,hp]; omega
    have hn : p.divX ≠ 0 := by
      intro e
      have hm := X_mul_divX_add p
      simp only [e,mul_zero,zero_add] at hm
      rw [←hm,natDegree_C] at hp
      omega
    obtain ⟨hdx',hc',hn'⟩ := ih hdx hn
    rw [binary_horner hp.le]
    have hbig : (u * binary u v n p.divX).natDegree=(n+1)*u.natDegree := by
      rw [natDegree_mul hu hn',hdx',Nat.add_mul,one_mul,Nat.add_comm]
    have hs : (C (p.coeff 0)*v^(n+1)).natDegree < (u * binary u v n p.divX).natDegree := by
      rw [hbig]
      apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_C,zero_add,natDegree_pow]
      exact Nat.mul_lt_mul_of_pos_left hd (by omega)
    have he := (natDegree_add_eq_left_of_natDegree_lt hs).trans hbig
    refine ⟨he,?_,?_⟩
    · rw [pow_succ,←mul_assoc]
      exact (hc.mul_left hc').add_mul_right_left _
    · intro h
      rw [h,natDegree_zero] at he
      exact (Nat.mul_pos (by omega) (show 0 < u.natDegree by omega)).ne he

theorem binary_derivative (h : p.natDegree ≤ n) :
    v^2*derivative (binary u v n p) -
      C (n:K)*v*derivative v * binary u v n p =
      (derivative u*v-u*derivative v)*binary u v n (derivative p) := by
  induction n generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (by omega : p.natDegree=0)]
    simp [binary,homogenize_C,homogenize_zero]
  | succ n ih =>
    have hd : p.divX.natDegree ≤ n := by rw [natDegree_divX_eq_natDegree_tsub_one]; omega
    have hd' : (derivative p.divX).natDegree ≤ n :=
      (natDegree_derivative_le _).trans (by omega)
    have he : derivative p=p.divX+X*derivative p.divX := by
      conv_lhs => rw [← X_mul_divX_add p]
      rw [_root_.map_add,derivative_mul,derivative_X,derivative_C,one_mul,add_zero]
    rw [he,binary_add,binary_step hd,binary_X_mul hd',binary_horner h,
      _root_.map_add,derivative_mul,derivative_mul,derivative_C,derivative_pow]
    simp only [Nat.succ_sub_one,Nat.cast_succ,map_add,map_one,pow_succ v n]
    linear_combination u * (ih hd)

theorem binary_coprime (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hc : IsCoprime p q) (hv : IsCoprime (binary u v n p) v) :
    IsCoprime (binary u v n p) (binary u v n q) := by
  obtain ⟨a,b,he⟩ := hc
  let k := max a.natDegree b.natDegree
  have h := hv.pow_right (n:=k+n)
  have ht := congrArg (binary u v (k+n)) he
  rw [binary_add,binary_mul (show a.natDegree ≤ k from le_max_left _ _) hp,
    binary_mul (show b.natDegree ≤ k from le_max_right _ _) hq,binary_one] at ht
  rw [←ht,add_comm,mul_comm (binary u v k a)] at h
  exact h.of_add_mul_left_right.of_mul_right_right

end ThreeCubesResearch.PellReturn
