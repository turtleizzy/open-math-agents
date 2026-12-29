import Dec29FXClusterJets

/-! Integral bases for (6) and (7) of Dec29FXMoving.md. The primal
coordinates here are scaled by S, the dual coordinates are not. -/

namespace ThreeCubesResearch.FX.Moving
open Stride Cluster

variable {D G N S h a b c e d t g : ℤ}

theorem completion (hn : D ≠ 0) (hc : IsCoprime N (D.gcd (G*d) : ℤ)) :
    ∃ h a b c e : ℤ, D=h*a ∧ G*d=h*b ∧ a*e-b*c=1 ∧ IsCoprime N h := by
  obtain ⟨a,pa⟩ := Int.gcd_dvd_left D (G*d)
  obtain ⟨b,pb⟩ := Int.gcd_dvd_right D (G*d)
  refine ⟨_,a,b,-D.gcdB (G*d),D.gcdA (G*d),pa,pb,?_,hc⟩
  have hne : (D.gcd (G*d) : ℤ) ≠ 0 := fun h => hn (by rw [pa,h,zero_mul])
  apply mul_left_cancel₀ hne
  calc
    _ = (↑(D.gcd (G*d))*a)*D.gcdA (G*d)+(↑(D.gcd (G*d))*b)*D.gcdB (G*d) := by ring
    _ = _ := by rw [← pa,← pb,← Int.gcd_eq_gcd_ab,mul_one]

def primal (N S G t g a b c e : ℤ) (x : Vec) : Vec :=
  ![S*x 0, S*(t*x 0+N*a*x 1+N^2*c*x 2),
    G*g*x 0+N*b*x 1+N^2*e*x 2]

def dual (N S G t g a b c e : ℤ) (x : Vec) : Vec :=
  let j := N*e*x 1-b*x 2
  let k := -N*c*x 1+a*x 2
  ![N^2*x 0-t*j-G*g*k,j,S*k]

theorem pairing (u : a*e-b*c=1) (N S G t g : ℤ) (x y : Vec) :
    dot (dual N S G t g a b c e x) (primal N S G t g a b c e y) =
      N^2*S*dot x y := by
  simp [dual,primal,dot]
  linear_combination N^2*S*(x 1*y 1+x 2*y 2)*u

theorem primal_cross (u : a*e-b*c=1) (N S G t g : ℤ) (x y : Vec) :
    cross (primal N S G t g a b c e x) (primal N S G t g a b c e y) =
      (N*S) • dual N S G t g a b c e (cross x y) := by
  ext i
  fin_cases i <;> simp [primal,dual,cross]
  · linear_combination N^3*S*(x 1*y 2-x 2*y 1)*u
  · ring
  · ring

theorem dual_cross (u : a*e-b*c=1) (N S G t g : ℤ) (x y : Vec) :
    cross (dual N S G t g a b c e x) (dual N S G t g a b c e y) =
      N • primal N S G t g a b c e (cross x y) := by
  ext i
  fin_cases i <;> simp [primal,dual,cross]
  · linear_combination N*S*(x 1*y 2-x 2*y 1)*u
  · linear_combination N*S*t*(x 1*y 2-x 2*y 1)*u
  · linear_combination N*G*g*(x 1*y 2-x 2*y 1)*u

theorem primal_det (u : a*e-b*c=1) (N S G t g : ℤ) (x y z : Vec) :
    det (primal N S G t g a b c e x) (primal N S G t g a b c e y)
        (primal N S G t g a b c e z) = N^3*S^2*det x y z := by
  have sc (r : ℤ) (v w : Vec) : dot (r • v) w = r*dot v w := by simp [dot]; ring
  unfold det
  rw [primal_cross u,sc,pairing u]
  ring

theorem dual_det (u : a*e-b*c=1) (N S G t g : ℤ) (x y z : Vec) :
    det (dual N S G t g a b c e x) (dual N S G t g a b c e y)
        (dual N S G t g a b c e z) = N^3*S*det x y z := by
  have sc (r : ℤ) (v w : Vec) : dot (r • v) w = r*dot w v := by simp [dot]; ring
  unfold det
  rw [dual_cross u,sc,pairing u]
  simp [dot]
  ring

theorem from_primal (u : a*e-b*c=1) (ha : D=h*a) (hb : G*d=h*b)
    {base s : ℤ} {v : Vec} (w : OnPrimal N G D base s g d v) (S : ℤ) :
    ∃ x, ![S*v 0,S*v 1,v 2] = primal N S G (base+D*s) g a b c e x := by
  obtain ⟨z,⟨l,hl⟩,⟨r,hr⟩⟩ := w
  refine ⟨![v 0,h*z+N*(e*l-c*r),a*r-b*l],?_⟩
  ext i
  fin_cases i <;> simp [primal]
  · rw [ha] at *
    left
    linear_combination hl-N^2*l*u
  · rw [show N*G*d*z=N*(h*b)*z by rw [mul_assoc N,hb]] at hr
    linear_combination hr-N^2*r*u

theorem to_primal (ha : D=h*a) (hb : G*d=h*b) (hc : IsCoprime N h)
    (S base s g' c e : ℤ) (x : Vec) :
    ∃ v : Vec, OnPrimal N G D base s g' d v ∧
      ![S*v 0,S*v 1,v 2] = primal N S G (base+D*s) g' a b c e x := by
  obtain ⟨i,j,u⟩ := hc
  refine ⟨![x 0,(base+D*s)*x 0+N*a*x 1+N^2*c*x 2,
    G*g'*x 0+N*b*x 1+N^2*e*x 2],?_,rfl⟩
  refine ⟨j*x 1,⟨c*x 2+i*a*x 1,?_⟩,⟨e*x 2+i*b*x 1,?_⟩⟩
  · simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [ha]
    linear_combination -N*a*x 1*u
  · simp
    rw [show N*G*d*(j*x 1)=N*(h*b)*(j*x 1) by rw [mul_assoc N,hb]]
    linear_combination -N*b*x 1*u

theorem from_dual (u : a*e-b*c=1) (ha : D=h*a) (hb : G*d=h*b)
    (hc : IsCoprime N h) {l m z : ℤ}
    (w : N^2 ∣ l+t*m+G*g*z) (v : N ∣ D*m+G*d*z) (S : ℤ) :
    ∃ x, ![l,m,S*z] = dual N S G t g a b c e x := by
  obtain ⟨q,hq⟩ := w
  rw [ha,hb,show h*a*m+h*b*z=h*(a*m+b*z) by ring] at v
  obtain ⟨r,hr⟩ := hc.dvd_of_dvd_mul_left v
  have hj : N*e*r-b*(c*m+e*z)=m := by linear_combination -e*hr+m*u
  have hk : -N*c*r+a*(c*m+e*z)=z := by linear_combination c*hr+z*u
  refine ⟨![q,r,c*m+e*z],?_⟩
  simp only [dual,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,hj,hk]
  have h0 : l=N^2*q-t*m-G*g*z := by linear_combination hq
  rw [h0]

theorem to_dual (ha : D=h*a) (hb : G*d=h*b) (u : a*e-b*c=1)
    (N S t g : ℤ) (x : Vec) :
    ∃ l m z : ℤ, ![l,m,S*z] = dual N S G t g a b c e x ∧
      N^2 ∣ l+t*m+G*g*z ∧ N ∣ D*m+G*d*z := by
  refine ⟨_,_, -N*c*x 1+a*x 2, rfl, ⟨x 0,?_⟩, ⟨h*x 1,?_⟩⟩
  · ring
  · rw [ha,hb]
    linear_combination N*h*x 1*u

#print axioms completion
#print axioms pairing
#print axioms primal_cross
#print axioms dual_cross
#print axioms primal_det
#print axioms dual_det
#print axioms from_primal
#print axioms to_primal
#print axioms from_dual
#print axioms to_dual

end ThreeCubesResearch.FX.Moving
