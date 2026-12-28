import Dec28XSTriTaylor
import Dec28XSTriSecond
import Dec28XSTriSeed
import Dec28XSDifferences

/-! A nonzero kth difference survives at exactly the prescribed ternary
precision on any progression of squares on the unit branch. -/
namespace ThreeCubesResearch.XS.Tri

open Differences

theorem inverse_unit {a p : ℤ} {j : ℕ} (ha : ¬3∣a) (hp : ¬3∣p) (hj : 0<j) :
    ∃ L : ℤ, ¬3∣L ∧ (3:ℤ)^j∣a*L-p := by
  have d : (3:ℤ)∣a*(a*p)-p := by
    rw [show a*(a*p)-p=(a^2-1)*p by ring]
    exact dvd_mul_of_dvd_left (unit_sq ha) _
  obtain ⟨L,_,e,g⟩ := simple (a*p) (a:=0) (b:=0) (c:=a) (d:= -p)
    (by simpa [sub_eq_add_neg] using d) (by simpa using ha) hj
  have := unit_mul ha hp
  exact ⟨L,by omega,by simpa [sub_eq_add_neg] using g⟩

theorem unit_pow {u : ℤ} (h : ¬3∣u) (k : ℕ) : ¬3∣u^k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; exact unit_mul ih h

theorem Taylor.root_mod {k : ℕ} (t : Taylor k) {j s : ℕ} (hs : 0<s) (le : j≤s*(k+1))
    {a x y p L : ℤ} (i : ℕ) (ha : ¬3∣a) (hx : 3∣x-1) (hy : 3∣y-1)
    (inv : (3:ℤ)^j∣a*x^2*L-p)
    (prog : (3:ℤ)^j∣a*(y^2-x^2)+3^s*p*i) :
    (3:ℤ)^j∣t.B*y-x*t.P (3^s*L*i) := by
  let z := (3:ℤ)^s*L*i
  have g : (3:ℤ)^j∣y^2-x^2*(1-z) := by
    apply cancel_pow ha
    obtain ⟨u,hu⟩ := inv
    obtain ⟨v,hv⟩ := prog
    refine ⟨v+3^s*i*u,?_⟩
    unfold z
    linear_combination hv + 3^s*(i:ℤ)*hu
  have d : (3:ℤ)^j∣t.P z^2-t.B^2*(1-z) := by
    rw [t.res]
    have h : (3:ℤ)^(s*(k+1))∣z^(k+1) := by
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd ((dvd_mul_right _ _).trans (dvd_mul_right _ _)) _
    exact dvd_mul_of_dvd_left ((pow_dvd_pow _ le).trans h) _
  have nz : ¬3∣t.B*y+x*t.P z := by
    have q : (3:ℤ)∣z :=
      (dvd_pow_self _ hs.ne').trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
    have vz : (3:ℤ)∣t.B-t.P z := by rw [t.val]; exact dvd_mul_of_dvd_left q _
    have a := dvd_mul_of_dvd_left hy t.B
    have b := dvd_mul_of_dvd_left hx (t.P z)
    rw [sub_mul,one_mul,mul_comm y] at a
    rw [sub_mul,one_mul] at b
    have := t.unit
    omega
  apply cancel_pow nz
  obtain ⟨u,hu⟩ := g
  obtain ⟨v,hv⟩ := d
  refine ⟨t.B^2*u-x^2*v,?_⟩
  change (t.B*y+x*t.P z)*(t.B*y-x*t.P z)=_
  linear_combination t.B^2*hu - x^2*hv

theorem Taylor.difference_mod {k : ℕ} (t : Taylor k) {j s : ℕ} (hs : 0<s)
    (le : j≤s*(k+1)) {a p L : ℤ} {y h : ℕ → ℤ} (ha : ¬3∣a)
    (inv : (3:ℤ)^j∣a*y 0^2*L-p) (hy : ∀ i, 3∣y i-1)
    (prog : ∀ i : ℕ, (3:ℤ)^j∣a*(y i^2-y 0^2)+3^s*p*i)
    (close : ∀ i, (3:ℤ)^j∣h i-2*y i) :
    (3:ℤ)^j∣t.B*D k h 0 - 2*y 0*(t.C*(3^s*L)^k) := by
  let f := fun i : ℕ => t.P (3^s*L*i)
  have mod' (i : ℕ) : (3:ℤ)^j∣t.B*h i-2*y 0*f i := by
    obtain ⟨u,hu⟩ := t.root_mod hs le i ha (hy 0) (hy i) inv (prog i)
    obtain ⟨v,hv⟩ := close i
    exact ⟨2*u+t.B*v,by unfold f; linear_combination 2*hu + t.B*hv⟩
  have d := D_dvd (f:=fun i => t.B*h i-2*y 0*f i) mod' k 0
  rw [Dsub _ (fun i => t.B*h i) (fun i => 2*y 0*f i),
    Dscale _ _ h,Dscale _ _ f] at d
  unfold f at d
  rwa [t.top] at d

theorem force_difference {a b x : ℤ} {j : ℕ} (ha : ¬3∣a) (hb : ¬3∣b)
    (d : (3:ℤ)^(j+1)∣a*x-3^j*b) : (3:ℤ)^j≤|x| := by
  have g : (3:ℤ)^j∣x := cancel_pow ha (by
    simpa using dvd_add ((pow_dvd_pow (3:ℤ) (Nat.le_succ j)).trans d)
      (dvd_mul_right ((3:ℤ)^j) b))
  have nz : x≠0 := by
    intro e
    rw [e,mul_zero,zero_sub,dvd_neg,pow_succ] at d
    exact hb ((mul_dvd_mul_iff_left (by positivity : (3:ℤ)^j≠0)).mp d)
  exact Int.le_of_dvd (abs_pos.mpr nz) ((dvd_abs ..).mpr g)

theorem Taylor.root_bound {k : ℕ} (t : Taylor k) {m : ℕ} {u : ℤ}
    (base : t.C=3^m*u) (unit : ¬3∣u) {s : ℕ} (hs : m<s)
    {a p : ℤ} {y h : ℕ → ℤ} (ha : ¬3∣a) (hp : ¬3∣p)
    (hy : ∀ i, 3∣y i-1)
    (prog : ∀ i : ℕ, (3:ℤ)^(k*s+m+1)∣a*(y i^2-y 0^2)+3^s*p*i)
    (close : ∀ i, (3:ℤ)^(k*s+m+1)∣h i-2*y i) :
    (3:ℤ)^(k*s+m)≤|D k h 0| := by
  have uy : ¬3∣y 0 := by have := hy 0; omega
  obtain ⟨L,hL,inv⟩ := inverse_unit (unit_mul ha (unit_pow uy 2)) hp
    (by omega : 0<k*s+m+1)
  have le : k*s+m+1≤s*(k+1) := by rw [Nat.mul_succ,Nat.mul_comm k s]; omega
  have d := t.difference_mod (by omega : 0<s) le ha inv hy prog close
  rw [base,mul_pow,←pow_mul,Nat.mul_comm s k] at d
  apply force_difference t.unit
    (unit_mul (unit_mul (unit_mul (by decide : ¬(3:ℤ)∣2) uy) unit) (unit_pow hL k))
  convert! d using 1
  rw [pow_add]
  ring

#print axioms Taylor.root_bound
end ThreeCubesResearch.XS.Tri
