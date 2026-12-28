import Dec28XSTriSeed

/-! Archimedean sizes and a controlled derivative for short binary lifts. -/
namespace ThreeCubesResearch.XS.Tri

def allowance (a t : ℤ) : ℤ := 13+9*|t|+|a*t^2|

theorem allowance_pos (a t : ℤ) : 1≤allowance a t := by
  unfold allowance
  linarith [abs_nonneg t,abs_nonneg (a*t^2)]

theorem size_pair {B Q t a u v : ℤ} (q : 1≤Q) (b : |B|≤9*Q)
    (p : 2*|u|<Q) (s : 2*|v|<3*Q) :
    |t*B+Q*u|≤allowance a t*Q^2 ∧ |B+Q*(v-a*t^2*u)|≤allowance a t*Q^2 := by
  have uu : |u|≤Q := by omega
  have vv : |v|≤3*Q := by omega
  have qq : 0≤Q := by omega
  have qq' : Q≤Q^2 := by nlinarith
  have au : |a*t^2| * |u|≤|a*t^2| * Q := mul_le_mul_of_nonneg_left uu (abs_nonneg _)
  have tv : |t| * |B|≤|t| * (9*Q^2) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  constructor
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg qq]
    unfold allowance
    nlinarith only [tv,mul_le_mul_of_nonneg_left uu qq,
      mul_nonneg (abs_nonneg (a*t^2)) (sq_nonneg Q),sq_nonneg Q]
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg qq]
    have h : |v-a*t^2*u|≤3*Q+|a*t^2| * Q := by
      apply (abs_sub _ _).trans
      rw [abs_mul]
      exact add_le_add vv au
    unfold allowance
    nlinarith only [b,qq',mul_le_mul_of_nonneg_left h qq,
      mul_nonneg (abs_nonneg t) (sq_nonneg Q),sq_nonneg Q]

theorem derivative_pair {a t Q B u v : ℤ} (ha : ¬3∣a) (ht : ¬3∣t)
    (hq : 3∣Q) (hb : ¬3∣B) (hu : 3∣u) (hv : 3∣v-1) :
    let x := t*B+Q*u
    let y := B+Q*(v-a*t^2*u)
    ¬3∣x ∧ ¬3∣y ∧ ∃ p : ℤ, ¬3∣p ∧ a*x^2-a*t^2*y^2=Q*p := by
  let l := v-a*t^2*u
  have ul : ¬3∣l := by
    have := dvd_mul_of_dvd_right hu (a*t^2)
    unfold l
    omega
  have h : ¬3∣u-t*l := by
    have := unit_mul ht ul
    omega
  have f : ¬3∣t*B := unit_mul ht hb
  have g := dvd_mul_of_dvd_left hq u
  have w := dvd_mul_of_dvd_left hq l
  have r : ¬3∣2*(t*B)+Q*(u+t*l) := by
    have := dvd_mul_of_dvd_left hq (u+t*l)
    omega
  refine ⟨by omega,by change ¬3∣B+Q*l; omega,a*(u-t*l)*(2*(t*B)+Q*(u+t*l)),
    unit_mul (unit_mul ha h) r,?_⟩
  unfold l
  ring

structure PairPoint (a t N : ℤ) (D : ℕ) (x y : ℤ) : Prop where
  sx : |x|≤allowance a t*3^(2*D)
  sy : |y|≤allowance a t*3^(2*D)
  ux : ¬3∣x
  uy : ¬3∣y
  derivative : ∃ p : ℤ, ¬3∣p ∧ a*x^2-a*t^2*y^2=3^D*p
  accurate : (3:ℤ)^(3*D+1) ∣ a*x^3+y^3-N

theorem Seed.solve {a n t N : ℤ} {e D : ℕ} (s : Seed a n t e)
    (hd : e+2≤D) (thick : (3:ℤ)^(e+2)∣N-n) :
    ∃ x y : ℤ, PairPoint a t N D x y := by
  obtain ⟨B,C,b,hb,hc,p⟩ := s.coarse hd thick
  obtain ⟨u,v,pu,pv,ru,rv,g⟩ := two_blocks (by omega : 2≤D) s.ua s.ut hb hc p
  rw [pow_succ'] at pv
  obtain ⟨a1,a2⟩ := size_pair (a:=a) (t:=t) (one_le_pow₀ (by decide)) b pu pv
  obtain ⟨h,i,j⟩ := derivative_pair s.ua s.ut
    (Q:=3^D) (dvd_pow_self _ (by omega)) hb ru rv
  rw [←pow_mul,Nat.mul_comm D 2] at a1 a2
  exact ⟨_,_,a1,a2,h,i,j,g⟩

theorem short_binary {a n r : ℤ} (hn : n≠0) (ha : ¬3∣a) (hr : ¬3∣r)
    (root : 9∣a*r^3+1-n) :
    ∃ t : ℤ, ∃ e : ℕ, ∀ D≥e+2, ∀ N : ℤ, (3:ℤ)^(e+2)∣N-n →
      ∃ x y : ℤ, PairPoint a t N D x y := by
  obtain ⟨t,e,s⟩ := get_seed hn ha hr root
  exact ⟨t,e,fun _ hd _ g => s.solve hd g⟩

#print axioms Seed.solve
#print axioms short_binary
end ThreeCubesResearch.XS.Tri
