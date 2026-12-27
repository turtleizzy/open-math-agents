import Dec27CRLine

/-! A cubic on an integral arithmetic progression crosses either level
threshold within a bound proportional to the square of the input. -/
namespace ThreeCubesResearch.CubicReturn.Line

def net (C g j r : ℤ) := 4*r^3-C*(g+j*r)
def gain (M C : ℤ) := (4+28*M)^3*C^2

variable {M C g j t H r : ℤ}

theorem large_value (hc : 0<C) (hg : 0<g) (hj : 0<j)
    (hr : C*(g+j)+|t|+1 ≤ r) : t≤net C g j r := by
  have h₁ := abs_nonneg t
  have h₂ := mul_pos hc (add_pos hg hj)
  have hr₁ : 1≤r := by omega
  have hr₂ : r^2≤r^3 := by nlinarith only [mul_le_mul_of_nonneg_right hr₁ (sq_nonneg r)]
  have u : C*(g+j*r) ≤ C*(g+j)*r := by
    apply le_trans (b := C*((g+j)*r))
    · apply mul_le_mul_of_nonneg_left _ hc.le
      nlinarith
    exact le_of_eq (by ring)
  have v : C*(g+j)*r ≤ r^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show C*(g+j)≤r by omega) (show 0≤r by omega)]
  unfold net
  nlinarith [le_abs_self t]

theorem crossing (hm : 0<M) (hc : 0<C) (hg : 0<g) (hj : 0<j)
    (hp : 0<r) (lo : net C g j r<t) :
    ∃ w : ℤ, r≤w ∧ M∣w-r ∧ net C g j w<t ∧ t≤net C g j (w+M) := by
  classical
  let P (i : ℕ) := t≤net C g j (r+M*i)
  have ex : ∃ i, P i := by
    let b := C*(g+j)+|t|+1
    refine ⟨b.toNat,large_value hc hg hj ?_⟩
    have m := mul_le_mul_of_nonneg_right (show 1≤M by omega) (show 0≤(b.toNat:ℤ) by omega)
    change b ≤ _
    omega
  have h := Nat.find_spec ex
  cases eqn : Nat.find ex with
  | zero =>
    rw [eqn] at h
    exact (lo.not_ge (by simpa [P] using h)).elim
  | succ i =>
    have p := Nat.find_min ex (m:=i) (by omega)
    rw [eqn] at h
    refine ⟨r+M*i,le_add_of_nonneg_right (by positivity),⟨i,by ring⟩,
      lt_of_not_ge p,?_⟩
    simpa [P,add_assoc,mul_add] using h

theorem small_jump (hm : 0<M) (hc : 0<C) (hj : 0<j) (hr : M≤r) :
    net C g j (r+M)-net C g j r≤28*M*r^2 := by
  have h₁ : r*M^2≤M*r^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hr (show 0≤r*M by nlinarith)]
  have h₂ : M^3≤M*r^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left
      (show M^2≤r^2 by nlinarith) hm.le]
  unfold net
  nlinarith only [h₁,h₂,mul_pos hc (mul_pos hj hm)]

theorem bound (hm : 0<M) (hc : 0<C) (hh : 0<H) (hr : 2*H≤r)
    (lo : net C g j r<4*H) {s m : ℤ} (hs : g+j*r ≤ s)
    (small : |m|≤4*H+28*M*r^2) : |m|^3≤gain M C*s^2 := by
  have hp : 1<r := by omega
  have h₁ : 4*H≤4*r^2 := by nlinarith
  have h₂ : r^3 ≤ C*s := by
    unfold net at lo
    nlinarith [mul_le_mul_of_nonneg_left hs hc.le,
      mul_le_mul_of_nonneg_right (show 1≤r by omega) (sq_nonneg r)]
  calc
    _ ≤ ((4+28*M)*r^2)^3 := by gcongr; nlinarith only [h₁,small]
    _ = (4+28*M)^3*(r^3)^2 := by ring
    _ ≤ (4+28*M)^3*(C*s)^2 := by gcongr
    _ = gain M C*s^2 := by unfold gain; ring

theorem bracket (hm : 0<M) (hc : 0<C) (hg : 0<g) (hj : 0<j)
    (hh : 0<H) (hr : 2*H≤r) (hM : M≤r) (lo : net C g j r< -4*H)
    (ht : t= -4*H ∨ t=4*H) :
    ∃ w : ℤ, r≤w ∧ M∣w-r ∧ |net C g j w|^3≤gain M C*(g+j*w)^2 ∧
      ((t= -4*H ∧ net C g j w< -4*H) ∨ (t=4*H ∧ 4*H≤net C g j w)) := by
  obtain ⟨y,l,m,p,z⟩ := crossing hm hc hg hj (show 0<r by omega)
    (show net C g j r<t by omega)
  have jmp := small_jump (g:=g) hm hc hj (hM.trans l)
  rcases ht with e|e
  · refine ⟨y,l,m,bound hm hc hh (hr.trans l) (by omega : net C g j y<4*H) le_rfl ?_,
      Or.inl ⟨e,by omega⟩⟩
    rw [abs_le]
    omega
  refine ⟨y+M,by omega,?_,bound hm hc hh (hr.trans l) (by omega : net C g j y<4*H) ?_ ?_,
    Or.inr ⟨e,by omega⟩⟩
  · rw [show y+M-r=(y-r)+M by ring]
    exact dvd_add m (dvd_refl _)
  · nlinarith
  rw [abs_le]
  omega

#print axioms bracket
end ThreeCubesResearch.CubicReturn.Line
