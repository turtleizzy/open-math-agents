import Dec28XSTriSimple
import Mathlib.Data.Nat.Prime.Int

/-! Second differences of three roots on the same ternary square branch. -/
namespace ThreeCubesResearch.XS.Tri

theorem cancel_pow {a b : ℤ} {j : ℕ} (ha : ¬3∣a) (h : (3:ℤ)^j∣a*b) :
    (3:ℤ)^j∣b := by
  have p : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  exact p.pow_dvd_of_dvd_mul_left j ha h

theorem first_difference {s : ℕ} {x p u v : ℤ} (hx : ¬3∣x) (hp : ¬3∣p)
    (hu : 3∣u-1) (hv : 3∣v-1)
    (h : (3:ℤ)^(2*s+1)∣2*x*(v^2-u^2)+3^s*p) :
    ∃ a : ℤ, ¬3∣a ∧ v-u=3^s*a := by
  have d := dvd_sub ((pow_dvd_pow (3:ℤ) (by omega : s≤2*s+1)).trans h)
    (dvd_mul_right ((3:ℤ)^s) p)
  rw [add_sub_cancel_right,show 2*x*(v^2-u^2)=2*x*(v+u)*(v-u) by ring] at d
  obtain ⟨a,ha⟩ := cancel_pow (unit_mul (unit_mul (by decide) hx) (by omega)) d
  refine ⟨a,?_,ha⟩
  have e := (pow_dvd_pow (3:ℤ) (by omega : s+1≤2*s+1)).trans h
  rw [show 2*x*(v^2-u^2)+3^s*p=3^s*(2*x*(v+u)*a+p) by
    linear_combination 2*x*(v+u)*ha,pow_succ] at e
  have f := (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^s≠0)).mp e
  intro ua
  have := dvd_mul_of_dvd_right ua (2*x*(v+u))
  omega

theorem second_difference {s : ℕ} {x p u v w : ℤ} (hx : ¬3∣x) (hp : ¬3∣p)
    (hu : 3∣u-1) (hv : 3∣v-1) (hw : 3∣w-1)
    (a : (3:ℤ)^(2*s+1)∣2*x*(v^2-u^2)+3^s*p)
    (b : (3:ℤ)^(2*s+1)∣2*x*(w^2-v^2)+3^s*p) :
    ∃ k : ℤ, ¬3∣k ∧ w-2*v+u=3^(2*s)*k := by
  obtain ⟨A,pA,eA⟩ := first_difference hx hp hu hv a
  obtain ⟨B,pB,eB⟩ := first_difference hx hp hv hw b
  have f : (3:ℤ)^(2*s+1)∣w^2-2*v^2+u^2 := by
    apply cancel_pow (unit_mul (by decide : ¬(3:ℤ)∣2) hx)
    convert! dvd_sub b a using 1
    ring
  have g : w^2-2*v^2+u^2=2*v*(w-2*v+u)+3^(2*s)*(A^2+B^2) := by
    rw [Nat.mul_comm 2 s,pow_mul,mul_add _ (A^2) (B^2),←mul_pow,←mul_pow,←eA,←eB]
    ring
  rw [g] at f
  have d := dvd_sub ((pow_dvd_pow (3:ℤ) (Nat.le_succ _)).trans f)
    (dvd_mul_right ((3:ℤ)^(2*s)) (A^2+B^2))
  rw [add_sub_cancel_right] at d
  obtain ⟨k,hk⟩ := cancel_pow (unit_mul (by decide : ¬(3:ℤ)∣2) (by omega)) d
  refine ⟨k,?_,hk⟩
  rw [hk,pow_succ _ (2*s),show 2*v*(3^(2*s)*k)+3^(2*s)*(A^2+B^2)=
    3^(2*s)*(2*v*k+(A^2+B^2)) by ring] at f
  have e := (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^(2*s)≠0)).mp f
  intro t
  have := dvd_mul_of_dvd_right t (2*v)
  have := unit_sq pA
  have := unit_sq pB
  omega

theorem margin {R u v w k : ℤ} (p : 0<R)
    (hu : 2*|u|<3*R) (hv : 2*|v|<3*R) (hw : 2*|w|<3*R)
    (hk : ¬3∣k) (eq : w-2*v+u=R*k) :
    8*|u|+R≤12*R ∨ 8*|v|+R≤12*R ∨ 8*|w|+R≤12*R := by
  by_contra! h
  have close (a : ℤ) (e : 2*|a|<3*R) (f : 12*R<8*|a|+R) :
      ∃ b : ℤ, 4*|2*a-3*R*b|<R := by
    rcases le_total 0 a with q|q
    · refine ⟨1,?_⟩
      rw [abs_of_nonneg q] at e f
      rw [mul_one]
      rw [abs_of_nonpos (by omega : 2*a-3*R≤0)]
      omega
    · refine ⟨-1,?_⟩
      rw [abs_of_nonpos q] at e f
      rw [mul_neg_one,abs_of_nonneg (by omega : 0≤2*a- -(3*R))]
      omega
  obtain ⟨a,ha⟩ := close u hu h.1
  obtain ⟨b,hb⟩ := close v hv h.2.1
  obtain ⟨c,hc⟩ := close w hw h.2.2
  have e : R*(2*k-3*(c-2*b+a))=(2*w-3*R*c)-2*(2*v-3*R*b)+(2*u-3*R*a) := by
    linear_combination -2*eq
  have l : |R*(2*k-3*(c-2*b+a))|<R := by
    rw [e,abs_lt]
    have i := abs_le.mp (le_refl |2*w-3*R*c|)
    have j := abs_le.mp (le_refl |2*v-3*R*b|)
    have t := abs_le.mp (le_refl |2*u-3*R*a|)
    constructor <;> omega
  have zero := Exchange.divisibility (dvd_mul_right _ _) l
  have := (mul_eq_zero.mp zero).resolve_left p.ne'
  omega

#print axioms second_difference
#print axioms margin
end ThreeCubesResearch.XS.Tri
