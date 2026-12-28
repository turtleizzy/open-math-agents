import Dec28XSTriPolynomial

/-! An integral derivative recurrence bounds the extra valuation of
the kth difference by the valuation of (2k-2) factorial. -/
namespace ThreeCubesResearch.XS.Tri

open Polynomial

theorem sqrt_coeff {k : ℕ} {P R : ℤ[X]} {B : ℤ} (unit : ¬3∣P.coeff 0)
    (sq : P^2-C (B^2)*(1-X)=X^(k+1)*R) (i : ℕ) (hi : i<k) :
    2*((i:ℤ)+1)*P.coeff (i+1)=(2*(i:ℤ)-1)*P.coeff i := by
  let H := C 2*(derivative P-X*derivative P)+P
  have e := congrArg (derivative (R:=ℤ)) sq
  simp only [map_sub,derivative_pow,derivative_mul,derivative_C,derivative_X,derivative_one,
    Nat.add_sub_cancel,zero_mul,zero_add,mul_one,zero_sub] at e
  have q : (X:ℤ[X])^k∣P*H := by
    refine ⟨(1-X)*(C ((k:ℤ)+1)*R+X*derivative R)+X*R,?_⟩
    unfold H
    rw [pow_succ _ k] at sq e
    norm_num at e sq ⊢
    linear_combination (1-X)*e+sq
  have nz : ¬X∣P := by
    rw [X_dvd_iff]
    intro g
    exact unit (by rw [g]; exact dvd_zero _)
  have f : (X:ℤ[X])^k∣H := prime_X.pow_dvd_of_dvd_mul_left k nz q
  have g := X_pow_dvd_iff.mp f i hi
  have w : (X*derivative P).coeff i=(i:ℤ)*P.coeff i := by
    cases i with
    | zero => simp
    | succ j => rw [coeff_X_mul,coeff_derivative]; push_cast; ring
  unfold H at g
  rw [coeff_add,coeff_C_mul,coeff_sub,coeff_derivative,w] at g
  linear_combination g

theorem leading_divides {P : ℤ[X]} {k d : ℕ} (unit : ¬3∣P.coeff 0)
    (eq : ∀ i : ℕ, i<k → 2*((i:ℤ)+1)*P.coeff (i+1)=(2*(i:ℤ)-1)*P.coeff i)
    (i : ℕ) (hi : i+1≤k) (m : ℤ)
    (h : (3:ℤ)^d∣m*(((i+1).factorial:ℤ)*P.coeff (i+1))) :
    (3:ℤ)^d∣m*((2*i).factorial:ℤ) := by
  induction i generalizing m with
  | zero =>
    apply cancel_pow unit
    have g := eq 0 hi
    norm_num at g h ⊢
    convert! dvd_mul_of_dvd_right h (-2) using 1
    linear_combination m*g
  | succ i ih =>
    have g := eq (i+1) hi
    have p : (3:ℤ)^d∣(m*(2*((i+1:ℕ):ℤ)-1))*(((i+1).factorial:ℤ)*P.coeff (i+1)) := by
      convert! dvd_mul_of_dvd_right h 2 using 1
      rw [Nat.factorial_succ (i+1)]
      push_cast at g ⊢
      linear_combination -m*((i+1).factorial:ℤ)*g
    have f := ih (by omega) _ p
    rw [show 2*(i+1)=2*i+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ (2*i)]
    convert! dvd_mul_of_dvd_right f (2*(i:ℤ)+2) using 1
    push_cast
    ring

theorem Taylor.order_bound {k d : ℕ} (t : Taylor k) (hk : 0<k)
    (h : (3:ℤ)^d∣t.C) : d<k := by
  obtain ⟨P,R,p,g,e⟩ := t.polynomial
  have unit : ¬3∣P.coeff 0 := by rw [p]; exact t.unit
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [e] at h
  have u := leading_divides unit (sqrt_coeff unit g) i le_rfl 1
    (d:=d) (by simpa using h)
  rw [one_mul] at u
  have v : (3:ℕ)^d∣(2*i).factorial := by exact_mod_cast u
  have q := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp v
  have b := sub_one_mul_padicValNat_factorial (p:=3) (2*i)
  omega

#print axioms sqrt_coeff
#print axioms Taylor.order_bound
end ThreeCubesResearch.XS.Tri
