import Dec26RSBicubic

/-! Primitive source and target after removal of a common three. -/
namespace ThreeCubesResearch.RaySufficiency.Bicubic

theorem rs {p q r s : ℤ} (ab : IsCoprime (A p q r s) (B p q r s)) :
    IsCoprime r s := by
  obtain ⟨i,j,h⟩ := ab
  unfold A B at h
  exact ⟨i*(p-q)+j*q,i*q-j*p,by linear_combination h⟩

theorem target_content {p q r s g : ℤ} (pq : IsCoprime p q)
    (ab : IsCoprime (A p q r s) (B p q r s))
    (hx : g ∣ X p q r s) (hy : g ∣ Y p q r s) (hz : g ∣ Z p q r s) :
    g ∣ 3 := by
  obtain ⟨i,j,hij⟩ := rs ab
  have hH : g ∣ (H p q)^2 := by
    rw [show (H p q)^2=(i*p*(2*q-p)-j*q*(q-2*p))*X p q r s+
        (j*(q^2-p^2)-i*q*(2*p-q))*Y p q r s by
          unfold X Y H
          linear_combination -(p^2-p*q+q^2)^2*hij]
    exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)
  have hp : IsCoprime g p := by
    have h : IsCoprime p (H p q) := by
      rw [show H p q=q^2+(p-q)*p by unfold H; ring]
      exact pq.pow_right.add_mul_right_right _
    exact (h.pow_right.of_isCoprime_of_dvd_right hH).symm
  have hq : IsCoprime g q := by
    have h : IsCoprime q (H p q) := by
      rw [show H p q=p^2+(q-p)*q by unfold H; ring]
      exact pq.symm.pow_right.add_mul_right_right _
    exact (h.pow_right.of_isCoprime_of_dvd_right hH).symm
  have ca : IsCoprime g (A p q r s) := by
    have h : IsCoprime (H p q) (A p q r s) := by
      obtain ⟨m,n,h⟩ := ab
      have hqH : IsCoprime q (H p q) := by
        rw [show H p q=p^2+(q-p)*q by unfold H; ring]
        exact pq.symm.pow_right.add_mul_right_right _
      obtain ⟨u,v,h'⟩ := hqH
      refine ⟨n*(v*B p q r s + u*r),m-n*u*p,?_⟩
      linear_combination h+n*B p q r s*h'-n*u*(relation p q r s).2
    exact h.pow_left.of_isCoprime_of_dvd_left hH
  have hsum : g ∣ p+q := ca.dvd_of_dvd_mul_right hz
  have hs : g ∣ 3*s := by
    apply (hp.mul_right hq).dvd_of_dvd_mul_right
    rw [← mul_assoc,← sum]
    exact dvd_add hx hz
  have hr : g ∣ 3*r := by
    apply (hq.pow_right (n:=2)).dvd_of_dvd_mul_right
    rw [show 3*r*q^2=Y p q r s+3*s*p^2+2*(r*q-s*p)*(p+q) by unfold Y; ring]
    exact dvd_add (dvd_add hy (dvd_mul_of_dvd_left hs _)) (dvd_mul_of_dvd_right hsum _)
  rw [show (3:ℤ)=i*(3*r)+j*(3*s) by linear_combination -3*hij]
  exact dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right hs _)

#print axioms target_content
end ThreeCubesResearch.RaySufficiency.Bicubic
