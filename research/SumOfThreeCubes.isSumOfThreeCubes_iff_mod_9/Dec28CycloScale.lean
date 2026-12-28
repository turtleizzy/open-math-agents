import Dec28CycloGap

/-! Rescale a seed to clear a fixed denominator in the chosen roots. -/
namespace ThreeCubesResearch.CycloGap

structure Point (P D A n l N p r W x δ : ℤ) : Prop where
  quad : r*W=F P D p
  back : p∣r^3-N
  linear : P*x=A*p+l*E P D p W
  height : 3*p*δ^2=4*n-4*x^3-p^3

variable {P D A G i n l N p r W x δ q : ℤ}

theorem Seed.dilate (s : Seed P D A G n l) (hq : q≠0) :
    Seed (q*P) (q*D) (q*A) (q*G) n l := by
  refine ⟨mul_ne_zero hq s.P0,mul_ne_zero hq s.D0,mul_ne_zero hq s.G0,s.l0,?_⟩
  linear_combination q^3*s.eq

theorem Point.dilate (h : Point P D A n l N p r W x δ) (hi : i=0 ∨ i=1)
    (co : E P D p W∣q*(3*P^2*D*δ-R P D G i p)) :
    ∃ t, Row (q*P) (q*D) (q*A) (q*G) i n l (q^6*N) p (q^2*r) W x (δ^2) t := by
  obtain ⟨z,hz⟩ := co
  have e : E (q*P) (q*D) p W=q*E P D p W := by unfold E L;ring
  have g : R (q*P) (q*D) (q*G) i p=q^3*R P D G i p := by unfold R;ring
  refine ⟨q*z,hi,?_,?_,?_,h.height,?_⟩
  · have c := h.quad
    unfold F at c ⊢
    linear_combination q^2*c
  · rw [show (q^2*r)^3-q^6*N=q^6*(r^3-N) by ring]
    exact dvd_mul_of_dvd_right h.back _
  · rw [e]
    linear_combination q*h.linear
  rw [e,g,show q*E P D p W*(q*z)+q^3*R P D G i p=q^3*(3*P^2*D*δ) by
    linear_combination -q^2*hz]
  ring

theorem joint_dvd {T : ℤ} (h : r*W=F P D p)
    (x : L P D p ∣ q*T) (y : W ∣ q*T) : E P D p W ∣ 3*P^2*q*T := by
  have id : 3*P^2 = r*W+L P D p*(2*P+D*p) := by
    rw [h];unfold F L;ring
  obtain ⟨a,ha⟩ := x
  obtain ⟨b,hb⟩ := y
  refine ⟨r*a+(2*P+D*p)*b,?_⟩
  rw [mul_assoc,id]
  unfold E
  linear_combination r*W*ha+L P D p*(2*P+D*p)*hb

theorem Point.joint (h : Point P D A n l N p r W x δ)
    (u : L P D p ∣ q*(P*δ-(2*i-1)*G*p)) (v : W ∣ q*(P*δ+G*p)) :
    E P D p W∣3*P^2*q*(3*P^2*D*δ-R P D G i p) := by
  apply joint_dvd h.quad
  · rw [show q*(3*P^2*D*δ-R P D G i p)=
        3*P*D*(q*(P*δ-(2*i-1)*G*p))-2*i*G*q*L P D p^2 by unfold R L;ring]
    exact dvd_sub (dvd_mul_of_dvd_right u _)
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _)
  rw [show q*(3*P^2*D*δ-R P D G i p)=3*P*D*(q*(P*δ+G*p))-2*i*G*q*(r*W) by
        rw [h.quad];unfold F R;ring]
  exact dvd_sub (dvd_mul_of_dvd_right v _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)

#print axioms Point.joint

end ThreeCubesResearch.CycloGap
