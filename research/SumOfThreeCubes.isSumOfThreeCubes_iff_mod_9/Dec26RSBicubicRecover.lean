import Dec26RSBicubicHard

/-! The source alone determines the parameters on the normalized
hard chart. First recover |A| by a gcd, then |B| by a square root.
The signed denominator fixes the sign of A. Congruence mod 9 fixes B.
The three linear tests reconstruct the full source. -/
namespace ThreeCubesResearch.RaySufficiency.Bicubic

def incidence (A B u v w : ℤ) : ℤ :=
  B^3*(2*A+B)*(u+v)+3*A^2*B^2*v+3*A^2*(A^2+A*B+B^2)*(u+w)

theorem rows (a b p q : ℤ) :
    U a b p q+V a b p q= -3*a^3*L a b p q ∧
    U a b p q+W a b p q= -b^3*C a b p q ∧
    incidence a b (U a b p q) (V a b p q) (W a b p q) = 0 := by
  unfold incidence U V W T L C
  refine ⟨?_,?_,?_⟩ <;> ring

theorem reconstruct {a b p q u v w : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hl : u+v= -a^3*L a b p q) (hc : 3*(u+w)= -b^3*C a b p q)
    (hi : incidence a b u v w=0) :
    U a b p q = 3*u ∧ V a b p q = 3*v ∧ W a b p q = 3*w := by
  obtain ⟨hL,hC,hI⟩ := rows a b p q
  have hv : V a b p q=3*v := by
    apply mul_left_cancel₀ (show 3*a^2*b^2 ≠ 0 from
      mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ ha)) (pow_ne_zero _ hb))
    unfold incidence at hi hI
    linear_combination hI-3*hi-b^3*(2*a+b)*(hL-3*hl)-
      3*a^2*(a^2+a*b+b^2)*(hC-hc)
  have hu : U a b p q=3*u := by linear_combination hL-3*hl-hv
  exact ⟨hu,hv,by linear_combination hC-hc-hu⟩

theorem extract {a b p q u v : ℤ}
    (ab : IsCoprime a b) (bq : IsCoprime b (3*q))
    (hl : u+v= -a^3*L a b p q) (g : ℤ) :
    (g ∣ a*b^2 ∧ g ∣ u+v) ↔ g ∣ a := by
  have c : IsCoprime b (L a b p q) := by
    rw [show L a b p q=q*a+(-p)*b by unfold L; ring]
    exact (bq.of_mul_right_right.mul_right ab.symm).add_mul_right_right _
  constructor
  · rintro ⟨hd,h⟩
    rw [hl] at h
    have cg := ((ab.symm.pow_right.neg_right.mul_right c).of_isCoprime_of_dvd_right h).symm
    exact cg.pow_right.dvd_of_dvd_mul_right hd
  · intro h
    exact ⟨dvd_mul_of_dvd_left h _,by
      rw [hl]
      exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_pow h (by decide))) _⟩

theorem orient {p q r s : ℤ} (hp : 9 ∣ p-5*q) (hr : 3 ∣ r-s) :
    9 ∣ A p q r s-B p q r s := by
  obtain ⟨h,hh⟩ := hp
  obtain ⟨j,hj⟩ := hr
  unfold A B
  rw [show p=5*q+9*h by omega, show r=s+3*j by omega]
  exact ⟨3*h*j+2*h*s+j*q+q*s,by ring⟩

#print axioms reconstruct
#print axioms extract
#print axioms orient
end ThreeCubesResearch.RaySufficiency.Bicubic
