import Dec28CycloPrime

/-! Every prime power factor takes one of two signs up to a fixed multiple. -/
namespace ThreeCubesResearch.CycloGap

variable {P D A G n l N p r W x δ m u : ℤ}

theorem replace_p (h : r*W=F P D p) (dv : m∣E P D p W) (d : m∣p*u) :
    m∣P^3*u := by
  obtain ⟨v,hv⟩ := dv
  obtain ⟨z,hz⟩ := d
  refine ⟨r*v*u+D^3*p^2*z,?_⟩
  linear_combination -u*mul_F h+r*u*hv+D^3*p^2*hz

theorem Point.product (s : Seed P D A G n l) (h : Point P D A n l N p r W x δ) :
    E P D p W∣3*P^4*(P*δ-G*p)*(P*δ+G*p) := by
  rw [show 3*P^4*(P*δ-G*p)*(P*δ+G*p)=
    P^3*(3*P*(P*δ-G*p)*(P*δ+G*p)) by ring]
  apply replace_p h.quad (dvd_refl _)
  refine ⟨4*n*r-12*A^2*p^2*l-12*A*p*l^2*E P D p W-4*l^3*E P D p W^2,?_⟩
  have w : (P*x)^3=(A*p+l*E P D p W)^3 := congrArg (· ^ 3) h.linear
  linear_combination P^3*h.height-4*w-p^3*s.eq-4*n*mul_F h.quad

theorem Point.sign (s : Seed P D A G n l) (h : Point P D A n l N p r W x δ)
    {e : ℕ} (hp : Prime m) (d : m^e∣E P D p W) :
    Choice (m^e) (6*G*P^7) (P*δ) (G*p) := by
  have f (u : ℤ) (du : m^e∣3*P^4*(P*δ+G*p-(P*δ-G*p))*u) :
      m^e∣6*G*P^7*u := by
    rw [show 6*G*P^7*u=P^3*(6*G*P^4*u) by ring]
    apply replace_p h.quad d
    convert du using 1
    ring
  exact (prime_difference hp (d.trans (h.product s))).imp (f _) (f _)

#print axioms Point.sign

end ThreeCubesResearch.CycloGap
