import Dec26RSBicubicContent

/-! The normalization by three, the exact denominator, and levels
in the residue classes ±3 modulo nine. -/
namespace ThreeCubesResearch.RaySufficiency.Bicubic

def Primitive (x y z : ℤ) : Prop := ∀ g : ℤ, g ∣ x → g ∣ y → g ∣ z → g ∣ 1

private theorem divide_content {x y z : ℤ}
    (c : ∀ g : ℤ, g ∣ 3*x → g ∣ 3*y → g ∣ 3*z → g ∣ 3) : Primitive x y z := by
  intro g a b d
  apply (mul_dvd_mul_iff_left (show (3:ℤ)≠0 by decide)).mp
  rw [mul_one]
  exact c _ (mul_dvd_mul_left _ a) (mul_dvd_mul_left _ b) (mul_dvd_mul_left _ d)

theorem normal {p q r s : ℤ}
    (pq : IsCoprime p q) (hpq : 3 ∣ p+q)
    (ab : IsCoprime (A p q r s) (B p q r s))
    (ap : IsCoprime (A p q r s) (p-q)) (bq : IsCoprime (B p q r s) (3*q)) :
    let a := A p q r s
    let b := B p q r s
    let d := a*b^2
    ∃ u v w x y z : ℤ,
      U a b p q = 3*u ∧ V a b p q = 3*v ∧ W a b p q = 3*w ∧
      X p q r s = 3*x ∧ Y p q r s = 3*y ∧ Z p q r s = 3*z ∧
      IsCoprime d u ∧ Primitive u v w ∧ Primitive x y z ∧
      F u v w = d^3*F x y z := by
  let a := A p q r s
  let b := B p q r s
  have hc : 3 ∣ C a b p q := by
    change 3 ∣ C (A p q r s) (B p q r s) p q
    rw [(relation p q r s).1]
    apply dvd_mul_of_dvd_right
    rw [show H p q=(p+q)^2-3*(p*q) by unfold H; ring]
    exact dvd_sub (dvd_pow hpq (by decide)) (dvd_mul_right _ _)
  have hk : 3 ∣ 2*a+b := by
    rw [show 2*a+b=(2*r-s)*(p+q)+3*((s-r)*q) by unfold a b A B; ring]
    exact dvd_add (dvd_mul_of_dvd_right hpq _) (dvd_mul_right _ _)
  have ht : 3 ∣ T a b p q := by
    unfold T
    exact dvd_sub (dvd_add
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _))
        (dvd_mul_of_dvd_right hk _)
  have hu : 3 ∣ U a b p q := dvd_neg.mpr ht
  have hv : 3 ∣ V a b p q :=
    dvd_sub ht (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hw : 3 ∣ W a b p q := dvd_sub ht (dvd_mul_of_dvd_right hc _)
  have hz : 3 ∣ Z p q r s := dvd_mul_of_dvd_left hpq _
  have hx : 3 ∣ X p q r s := by
    rw [show X p q r s=3*(s*p*q)-Z p q r s by linear_combination sum p q r s]
    exact dvd_sub (dvd_mul_right _ _) hz
  have hy : 3 ∣ Y p q r s := by
    rw [show Y p q r s=3*(r*q^2-s*p^2)+2*(s*p-r*q)*(p+q) by unfold Y; ring]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hpq _)
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  obtain ⟨w,hw⟩ := hw
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  obtain ⟨z,hz⟩ := hz
  have hden := denominator ab ap bq
  refine ⟨u,v,w,x,y,z,hu,hv,hw,hx,hy,hz,?_,?_,?_,?_⟩
  · exact hden.of_isCoprime_of_dvd_right (by rw [hu]; exact dvd_mul_left _ _)
  · apply divide_content
    rw [←hu,←hv,←hw]
    exact fun _ => input_content pq hden
  · apply divide_content
    rw [←hx,←hy,←hz]
    exact fun _ => target_content pq ab
  have e := input a b p q
  rw [hu,hv,hw,← target,hx,hy,hz] at e
  apply mul_left_cancel₀ (show (27:ℤ)≠0 by decide)
  change 27*F u v w=27*((a*b^2)^3*F x y z)
  unfold F at e ⊢
  linear_combination e

#print axioms normal
end ThreeCubesResearch.RaySufficiency.Bicubic
