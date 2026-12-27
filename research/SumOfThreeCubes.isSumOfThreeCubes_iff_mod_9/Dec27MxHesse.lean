import Dec27MxBound

/-! Exact integral coordinates on a plane cubic of fixed frame determinant. -/
namespace ThreeCubesResearch.GUCone.Approx

def T (n k w y : ℤ) :=
  w^3-(n+3*k)*y^3-3*(n+2*k)*w*y-(n^2+3*n*k+3*k^2)

variable {n k x y z w d : ℤ}

theorem T_eq (n k w y : ℤ) :
    let d := w+y^2
    let A := y*d+k
    let B := w*y+n+k
    T n k w y=d^3-(A^2+A*B+B^2) := by
  simp only [T]
  ring

theorem T_of_K (en : x^3+y^3+z^3=n) (ek : K x y z=k)
    (ew : w=x^2-x*z+z^2-y^2) :
    T n k w y=0 ∧ w+y^2∣k ∧
    (w+y^2)*x= -(y*(w+y^2)+k) ∧ (w+y^2)*z=w*y+n+k := by
  rw [←en,←ek,ew]
  unfold K T
  refine ⟨?_,⟨-(x+y),?_⟩,?_,?_⟩ <;> ring

private theorem dvd_last {A B : ℤ} (ha : d∣A) (h : d^3=A^2+A*B+B^2) :
    d∣B := by
  apply (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp
  obtain ⟨u,hu⟩ := ha
  refine ⟨B-A+u^3,?_⟩
  rw [hu] at h ⊢
  linear_combination (d*u-B)*h

theorem realize_T (hk : k≠0) (h : T n k w y=0) (hd : w+y^2∣k) :
    ∃ x z : ℤ, x^3+y^3+z^3=n ∧ K x y z=k ∧ x^2-x*z+z^2=w+y^2 := by
  let d := w+y^2
  have nd : d≠0 := by
    intro e
    exact hk (zero_dvd_iff.mp ((show w+y^2=0 from e) ▸ hd))
  have ha : d∣y*d+k := dvd_add (dvd_mul_left _ _) hd
  have hv : d^3=(y*d+k)^2+(y*d+k)*(w*y+n+k)+(w*y+n+k)^2 :=
    sub_eq_zero.mp ((T_eq n k w y).symm.trans h)
  obtain ⟨z,ez⟩ := dvd_last ha hv
  obtain ⟨x,ex⟩ := dvd_neg.mpr ha
  have ee : y*d+k= -(d*x) := by omega
  rw [ee,ez] at hv
  have hj : x^2-x*z+z^2=d := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nd)
    linear_combination -hv
  refine ⟨x,z,?_,?_,hj⟩
  · have e : (x+z)*d+y^3=n := by
      dsimp [d] at ex ez ⊢
      linear_combination -ex-ez
    rw [←e,←hj]
    ring
  · unfold K
    rw [hj]
    linear_combination ex

theorem hesse_iff (n k y : ℤ) (hk : k≠0) :
    (∃ x z : ℤ, x^3+y^3+z^3=n ∧ K x y z=k) ↔
    ∃ w : ℤ, T n k w y=0 ∧ w+y^2∣k := by
  constructor
  · rintro ⟨x,z,en,ek⟩
    have h := T_of_K en ek rfl
    exact ⟨_,h.1,h.2.1⟩
  rintro ⟨w,h,hd⟩
  obtain ⟨x,z,en,ek,_⟩ := realize_T hk h hd
  exact ⟨x,z,en,ek⟩

#print axioms hesse_iff
end ThreeCubesResearch.GUCone.Approx
