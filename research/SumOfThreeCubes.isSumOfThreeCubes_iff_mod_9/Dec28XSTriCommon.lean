import Dec28XSTriEarly

/-! The derivative change after a common shift at depth j has exact
valuation j+1. This prevents a second common shift before depth r. -/
namespace ThreeCubesResearch.XS.Tri.Early

open Six
variable {n : ℤ} {x y z : Ternary} {j J r : ℕ}

def quadratic (a b c t : ℤ) := a^2+b^2+c^2+t*(a+b+c)+t^2

theorem jump_unit {a : ℤ} (h : |a|≤1) (u : a≠0) : ¬3∣a := by
  rw [abs_le] at h
  omega

theorem Good.common (h : Good x y z n r j) (k : Good x y z n r (j+1))
    (hn : 9∣n-3) (hj : 2≤j) (hr : 2≤r) (a : x.step j≠0)
    (b : y.step j=x.step j) (c : z.step j=x.step j) :
    27∣n-12 ∧ 9∣x.val j+y.val j+z.val j-6 ∧
      (3:ℤ)^r∣quadratic (x.val j) (y.val j) (z.val j) (3^j*x.step j) := by
  unfold Good at h k
  rw [x.next,y.next,z.next,b,c] at k
  have d := dvd_sub ((pow_dvd_pow (3:ℤ) (by omega : j+(r+1)≤j+1+(r+1))).trans k) h
  have e : (3:ℤ)^r∣quadratic (x.val j) (y.val j) (z.val j) (3^j*x.step j) := by
    apply cancel_pow (jump_unit (x.short j) a)
    apply (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^(j+1)≠0)).mp
    rw [show j+(r+1)=j+1+r by omega,pow_add _ (j+1) r] at d
    convert! d using 1
    unfold quadratic
    rw [pow_succ]
    ring
  have s : 9∣x.val j^2+y.val j^2+z.val j^2 := by
    have f : (9:ℤ)∣3^j*x.step j := dvd_mul_of_dvd_left (pow_dvd_pow _ hj) _
    have g := dvd_mul_of_dvd_left f (x.val j+y.val j+z.val j+3^j*x.step j)
    convert! dvd_sub ((pow_dvd_pow (3:ℤ) hr).trans e) g using 1
    unfold quadratic
    ring
  obtain ⟨p,q,u⟩ := signs hn (x:=x.val j) (y:=y.val j) (z:=z.val j)
    ((pow_dvd_pow (3:ℤ) (by omega : 2≤j+(r+1))).trans h)
  obtain ⟨m,w⟩ := common_class p q u
    ((pow_dvd_pow (3:ℤ) (by omega : 3≤j+(r+1))).trans h) s
  exact ⟨m,w,e⟩

theorem no_second {x y z a t : ℤ} (hj : 2≤j) (hr : j+1<r)
    (u : ¬3∣a) (s : 9∣x+y+z-6) (p : (3:ℤ)^(j+1)∣t)
    (f : (3:ℤ)^r∣quadratic x y z (3^j*a))
    (g : (3:ℤ)^r∣quadratic (x+3^j*a) (y+3^j*a) (z+3^j*a) t) : False := by
  have bt : (9:ℤ)∣t := (pow_dvd_pow (3:ℤ) (by omega : 2≤j+1)).trans p
  have ba : (9:ℤ)∣3^j*a := dvd_mul_of_dvd_left (pow_dvd_pow _ hj) _
  obtain ⟨b,hb⟩ : (3:ℤ)∣x+y+z+2*(3^j*a)+t := by omega
  have ub : ¬3∣b := by omega
  obtain ⟨w,hw⟩ := p
  have d := (pow_dvd_pow (3:ℤ) (show j+1+1≤r from hr)).trans (dvd_sub g f)
  have e : (3:ℤ)^(j+1)*3∣3^(j+1)*((a+3*w)*b) := by
    rw [←pow_succ]
    convert! d using 1
    unfold quadratic
    rw [pow_succ _ j] at hw ⊢
    rw [←mul_assoc _ _ b,show (3:ℤ)^j*3*(a+3*w)=3*(3^j*a+t) by
      linear_combination -3*hw]
    linear_combination -(3^j*a+t)*hb
  exact (unit_mul (by omega : ¬3∣a+3*w) ub)
    ((mul_dvd_mul_iff_left (by positivity : (3:ℤ)^(j+1)≠0)).mp e)

#print axioms Good.common
#print axioms no_second
end ThreeCubesResearch.XS.Tri.Early
