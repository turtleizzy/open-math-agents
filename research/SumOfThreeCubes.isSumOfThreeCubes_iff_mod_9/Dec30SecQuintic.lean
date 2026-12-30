import Dec30SecFiber
import Dec30QCRotate

/-! Every rational specialization of the rotated quintic is an incidence of the secant. -/
namespace ThreeCubesResearch.SecantMap

open GURotateSecant QC.Rotate
set_option maxHeartbeats 1900000

theorem image_scale {n s d u z : ℚ} (h : ImageAt n s d u z) (a : ℚ) :
    ImageAt (a^3*n) (a*s) (a*d) (a*u) (a*z) := by
  obtain ⟨b,c,hz,hw,hu,hd⟩ := h
  refine ⟨a*b,a^2*c,?_,?_,?_,?_⟩
  · unfold V at hz ⊢
    linear_combination a^3*hz
  · unfold W at hw ⊢
    linear_combination a^7*hw
  · unfold B at hu ⊢
    linear_combination a^3*hu
  · unfold Q P at hd ⊢
    linear_combination a^4*hd

theorem quintic {y t : ℚ} (hq : den y t≠0) :
    ImageAt t (left y t/den y t+right y t/den y t)
      (left y t/den y t-right y t/den y t) (third y t/den y t) (-1) := by
  have hy : y≠0 := by intro h;apply hq;simp [den,h]
  let h := (-1-t-2*y^3)/(3*y)
  have hw : W t y h = -l (y^3) t/(9*y^3) := by
    unfold W h l
    field_simp
    ring
  rw [← add_div,← sub_div]
  refine ⟨y,h,?_,?_,?_,?_⟩
  · unfold V h
    field_simp
    ring
  · rw [hw,QC.Rotate.pair]
    field_simp
    unfold den
    ring
  · have ht := QC.Rotate.linear y t
    unfold B h
    field_simp
    linear_combination ht
  · rw [QC.Rotate.pair]
    field_simp
    unfold Q P h left right den l axis p
    field_simp
    ring

theorem scaled_quintic {y n a : ℚ} (ha : a≠0) (hq : den y (n*a^3)≠0) :
    let t := n*a^3
    let w := a*den y t
    ImageAt n (left y t/w+right y t/w)
      (left y t/w-right y t/w) (third y t/w) (-a⁻¹) := by
  dsimp only
  have h := image_scale (quintic hq) a⁻¹
  rw [show (a⁻¹)^3*(n*a^3)=n by field_simp] at h
  convert h using 1 <;> ring

#print axioms scaled_quintic

end ThreeCubesResearch.SecantMap
