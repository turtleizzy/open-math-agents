import Dec28XSTriRootDiff
import Dec28XSTriMove
import Dec28XSTriProtected

/-! Using any fixed finite difference order k, some balanced root among
k+1 choices is separated from the endpoints by a uniform fraction. -/
namespace ThreeCubesResearch.XS.Tri

open Differences

theorem Taylor.far_index {k : ℕ} (t : Taylor k) {m : ℕ} {u : ℤ}
    (base : t.C=3^m*u) (unit : ¬3∣u) {s : ℕ} (hs : m<s)
    {a p : ℤ} {y : ℕ → ℤ} (ha : ¬3∣a) (hp : ¬3∣p)
    (hy : ∀ i, 3∣y i-1)
    (prog : ∀ i : ℕ, (3:ℤ)^(k*s+m+1)∣a*(y i^2-y 0^2)+3^s*p*i)
    (center : ∀ i, 2*|y i|<3^(k*s+m+1)) :
    ∃ i≤k, (3:ℤ)^(k*s+m)≤2^k*(3^(k*s+m+1)-2*|y i|) := by
  let q := (3:ℤ)^(k*s+m+1)
  let h := fun i => if 0≤y i then 2*y i-q else 2*y i+q
  have e (i : ℕ) : q∣h i-2*y i := by
    unfold h
    split
    · exact ⟨-1,by ring⟩
    · exact ⟨1,by ring⟩
  have val (i : ℕ) : |h i|=q-2*|y i| := by
    have d : 2*|y i|<q := center i
    unfold h
    split
    next p =>
      rw [abs_of_nonneg p] at d ⊢
      rw [abs_of_nonpos (by omega : 2*y i-q≤0)]
      omega
    next p =>
      have f := le_of_not_ge p
      rw [abs_of_nonpos f] at d ⊢
      rw [abs_of_nonneg (by omega : 0≤2*y i+q)]
      omega
  have w := t.root_bound base unit hs ha hp hy prog e
  by_contra! none
  have g := bound k (fun i => (2:ℤ)^k*h i) (B:=3^(k*s+m)) (by
    intro i hi
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤2^k),val]
    exact none i hi)
  rw [Dscale _ _ h,abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤2^k)] at g
  exact (not_lt.mpr w) (lt_of_mul_lt_mul_left g (by positivity))

theorem Curve.far_index (f : Curve) {k : ℕ} (t : Taylor k) {m : ℕ} {u : ℤ}
    (base : t.C=3^m*u) (unit : ¬3∣u) {s : ℕ} (hs : m<s)
    (qQ : (3:ℤ)^(k*s+m+1)∣f.Q^2) (qA : (3:ℤ)^(k*s+m+1)∣f.Q*3^s) :
    ∃ (h : ℤ) (z : ℤ_[3]), |h|≤((k:ℤ)+2)*3^s ∧
      2*(f.X h:ℤ_[3])*z^2=f.V h ∧
      (3:ℤ)^(k*s+m)≤2^k*(3^(k*s+m+1)-2*|(digits z).val (k*s+m+1)|) := by
  obtain ⟨b,p,q,a⟩ := f.initial
  let A := (3:ℤ)^s
  let l := k*s+m+1
  have pa : 1≤A := one_le_pow₀ (by decide)
  have da : 3∣A := dvd_pow_self _ (by omega)
  have sol (i : ℕ) : ∃ z : ℤ_[3], 2*(f.X (b+A*i):ℤ_[3])*z^2=f.V (b+A*i) ∧
      ∀ j : ℕ, 0<j → 3∣(digits z).val j-1 :=
    square_branch (f.unit _) (f.square_mod a (dvd_mul_of_dvd_left da (i:ℤ)))
  choose z ez rz using sol
  let y := fun i => (digits (z i)).val l
  have prog (i : ℕ) : (3:ℤ)^l∣2*f.x*(y i^2-y 0^2)+3^s*f.p*i := by
    have a0 := square_residue (ez 0) l
    simp only [Nat.cast_zero,mul_zero,add_zero] at a0
    have u' : (3:ℤ)^l∣f.Q*(A*i) := by
      rw [←mul_assoc]
      exact dvd_mul_of_dvd_left qA _
    have p' := f.root_diff qQ u' a0 (square_residue (ez i) l)
    rw [show 3^s*f.p*i=A*i*f.p by unfold A; ring]
    exact p'
  obtain ⟨i,hi,h⟩ := t.far_index base unit hs
    (unit_mul (by decide : ¬(3:ℤ)∣2) f.ux) f.up
    (fun i => rz i l (by unfold l; omega)) prog (fun i => (digits (z i)).centered l)
  refine ⟨b+A*i,z i,?_,ez i,h⟩
  have e : (i:ℤ)≤k := by exact_mod_cast hi
  change |b+A*i|≤((k:ℤ)+2)*A
  rw [abs_of_nonneg (add_nonneg p (mul_nonneg (by omega) (by positivity)))]
  nlinarith [mul_le_mul_of_nonneg_left e (by omega : 0≤A)]

#print axioms Taylor.far_index
#print axioms Curve.far_index
end ThreeCubesResearch.XS.Tri
