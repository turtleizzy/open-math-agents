import Dec30CBForm

/-! Exact divisibility tests for the quadratic pencil, including all primes of the toric coordinates. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2100000

variable {n a b c d u v g x y z : ℤ}

theorem both (e : IsCoprime u v) :
    g ∣ A a b u v ∧ g ∣ B a b u v ↔
      g ∣ (a-b)*(u*v) ∧ g ∣ a*u*H u v ∧ g ∣ b*v*H u v := by
  obtain ⟨r,s,t⟩ := basic (a:=a) (b:=b) (u:=u) (v:=v)
  rw [← mul_assoc,← r,← s,← t]
  constructor
  · rintro ⟨i,j⟩
    exact ⟨dvd_sub i j,dvd_sub (dvd_mul_of_dvd_right i _) (dvd_mul_of_dvd_right j _),
      dvd_sub (dvd_mul_of_dvd_right j _) (dvd_mul_of_dvd_right i _)⟩
  rintro ⟨⟨k,hk⟩,⟨i,hi⟩,⟨j,hj⟩⟩
  obtain ⟨p,q,h⟩ := e
  have Hx : g ∣ A a b u v := by
    refine ⟨p*(i-v*k)+q*(j+(u+v)*k),?_⟩
    linear_combination p*hi+q*hj+(q*(u+v)-p*v)*hk-A a b u v*h
  have Hy := dvd_sub Hx (show g ∣ A a b u v-B a b u v from ⟨k,hk⟩)
  rw [sub_sub_cancel] at Hy
  exact ⟨Hx,Hy⟩

def small (a b d u v : ℤ) : ℤ := Int.gcd (Int.gcd (a*u) (b*v)) d

theorem content (e : IsCoprime u v) :
    g ∣ A a b u v ∧ g ∣ B a b u v ∧ g ∣ d*H u v ↔
      g ∣ (a-b)*(u*v) ∧ g ∣ small a b d u v*H u v := by
  rw [← and_assoc,both e,and_assoc]
  let j : ℤ := Int.gcd (a*u) (b*v)
  let k := small a b d u v
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨⟨ha,hb⟩,hd⟩
    have h : g ∣ j*H u v := by
      unfold j
      rw [Int.gcd_eq_gcd_ab,add_mul,mul_right_comm (a*u),mul_right_comm (b*v)]
      exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
    change g ∣ (Int.gcd j d : ℤ)*H u v
    rw [Int.gcd_eq_gcd_ab,add_mul,mul_right_comm j,mul_right_comm d]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left hd _)
  intro h
  have m : k ∣ j := Int.gcd_dvd_left _ _
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact h.trans (mul_dvd_mul_right (m.trans (Int.gcd_dvd_left _ _)) _)
  · exact h.trans (mul_dvd_mul_right (m.trans (Int.gcd_dvd_right _ _)) _)
  exact h.trans (mul_dvd_mul_right (show k ∣ d from Int.gcd_dvd_right _ _) _)

theorem Hit.cross (w : Hit n a b d u v g) : g ∣ (a-b)*(u*v) ∧ g ∣ small a b d u v*H u v :=
  (content w.dir).mp ⟨w.da,w.db,w.dz⟩

theorem Hit.den (w : Hit n a b d u v g) : g ∣ (a-b)*d := by
  obtain ⟨i,j,eq⟩ := hcop w.dir
  obtain ⟨k,hk⟩ := w.cross.1
  obtain ⟨l,hl⟩ := w.dz
  refine ⟨i*(a-b)*l+j*d*k,?_⟩
  linear_combination i*(a-b)*hl+j*d*hk-(a-b)*d*eq

theorem Hit.norm (w : Hit n a b d u v g) : H u v ∣ n*(a-b)^3 := by
  apply ((hcop w.dir).pow_right (n:=3)).dvd_of_dvd_mul_right
  rw [mul_assoc,← mul_pow]
  exact (show H u v ∣ n*g^3 from ⟨form n a b u v,w.test.symm⟩).trans
    (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd w.cross.1 _))

theorem Hit.third (w : Hit n a b d u v g) (e : d*H u v=g*z) : z ∣ n*d*(a-b)^2 := by
  obtain ⟨i,j,h⟩ := (hcop w.dir).pow_right (n:=2)
  obtain ⟨k,hk⟩ := w.cross.1
  have wz : z*form n a b u v=n*d*g^2 := by
    apply mul_left_cancel₀ w.nz
    linear_combination d*w.test-form n a b u v*e
  refine ⟨i*n*(a-b)^2*g+j*k^2*form n a b u v,?_⟩
  linear_combination i*n*(a-b)^2*e-j*k^2*wz+
    j*n*d*((a-b)*(u*v)+g*k)*hk-n*d*(a-b)^2*h

#print axioms content
#print axioms Hit.den
#print axioms Hit.norm
#print axioms Hit.third

end ThreeCubesResearch.Bridge
