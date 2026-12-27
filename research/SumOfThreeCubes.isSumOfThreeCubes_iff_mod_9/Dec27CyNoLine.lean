import Dec27CyRigid

/-! Any point with the required determinant has no nonzero affine direction at these levels. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

variable {r : ℝ} {n a b : ℤ} {A B C : Vec ℤ}

theorem Once.unit_row (h : Once n) {s x y z : ℤ} (e : s^3-n=3*x*y*z) :
    ¬3∣x ∧ ¬3∣y ∧ ¬3∣z := by
  have p : 3∣s^3 := by
    obtain ⟨m,hm⟩ := h.divides
    exact ⟨m+x*y*z,by linear_combination e+hm⟩
  obtain ⟨k,hk⟩ := Int.prime_three.dvd_of_dvd_pow p
  have b : ¬3∣x*y*z := by
    rintro ⟨l,hl⟩
    apply h.unit
    refine ⟨3*k^3-l,?_⟩
    rw [hk] at e
    linear_combination -e-3*hl
  exact ⟨fun d => b (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _),
    fun d => b (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _),
    fun d => b (dvd_mul_of_dvd_right d _)⟩

theorem Once.no_line (h : Once n) (hr : r^3=n)
    (ha : Allowed n a) (hb : Allowed n b) (hA : a∣N n A) (hB : b∣N n B)
    (hit : (form r a b A B C).det=wanted r a b) {U V W : Vec ℤ}
    (hf : Affine (form r a b A B C) (form r a b U V W)) :
    U=null ∧ V=null ∧ W=null := by
  have s0 := (system_iff h.noncube hr ha hb hA hB).mpr hit
  obtain ⟨x,hx⟩ := hA
  obtain ⟨y,hy⟩ := hB
  obtain ⟨s,hs⟩ := s0.decode.1
  let z := 2*s-x-y

  have hz : N n C=3*(a*b)^2*z := by
    have h1 := s0.balance
    unfold defect at h1
    rw [hx,hy,hs] at h1
    unfold z
    linear_combination h1
  have ha0 : a ≠ 0 := by have := ha.1;omega
  have hb0 : b ≠ 0 := by have := hb.1;omega
  have hrow := prod_norm n A B C
  rw [hx,hy,hz,show N n (triple n A B C)=(a*b)^3*(s^3-n) by
    unfold N;rw [s0.lin,s0.quad,hs];ring] at hrow
  have he : s^3-n=3*x*y*z := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (mul_ne_zero ha0 hb0))
    linear_combination hrow
  obtain ⟨ux,uy,uz⟩ := h.unit_row he
  exact h.rigid hr ha0 hb0 (d:=3*(a*b)^2) (by positivity)
    (by rw [hx];ring) (by rw [hy];ring) hz ux uy uz hf

#print axioms Once.no_line

end
end ThreeCubesResearch.CycleMatrix
