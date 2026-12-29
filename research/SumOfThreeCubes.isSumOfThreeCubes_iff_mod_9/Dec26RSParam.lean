import Dec26GCMatrix

/-! Homogeneous integral formulas for the degree-three map in Dec26RSParam.
The function-field degree and local approximation are on paper. -/
namespace ThreeCubesResearch.RaySufficiency.Param
open Dec26GCMatrix Matrix

def disc (A p q r : ℤ) : ℤ :=
  p^2*q^2-4*A*q^3-4*p^3*r-27*A^2*r^2+18*A*p*q*r

def form (A p q r s t : ℤ) : ℤ := A*s^3+p*s^2*t+q*s*t^2+r*t^3

def T (u v w : ℤ) : ℤ := 3*(u^2+v^2+w^2+u*v+v*w+w*u)

def L (u v w : ℤ) : ℤ := -3*(u+v+w)*T u v w+9*u*v*w

def comm (u v w : ℤ) : Mat :=
  !![2*u+v+w, u-v-w, -u+v+w;
     u-v-w, -u+v-2*w, 4*u+2*v+2*w;
     -u+v+w, u+2*v+2*w, -u-2*v+w]

theorem bracket (a b c x y z : ℤ) :
    M a b c*M x y z-M x y z*M a b c =
      comm (b*z-c*y) (c*x-a*z) (a*y-b*x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, comm] <;> ring

set_option maxRecDepth 3200
set_option maxHeartbeats 1800000 in
theorem det_spectral {a b c n d : ℤ} (e : a^3+b^3+c^3=n*d^3)
    (u v w ξ η : ℤ) (h : a*u+b*v+c*w=0) :
    ((d*ξ) • (1 : Mat)+η • M a b c-d • comm u v w).det =
    d^3*(ξ^3-3*T u v w*ξ-L u v w+n*η^3) := by
  simp only [det_fin_three, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp [M, comm, T, L]
  linear_combination η^3*e + (3*d*η^2*(a+b+c) - 6*d^2*ξ*η + 9*d^2*η*(u+v+w))*h

set_option maxHeartbeats 2500000 in
theorem discr (a b c x y z : ℤ) :
    let u := b*z-c*y
    let v := c*x-a*z
    let w := a*y-b*x
    disc (a^3+b^3+c^3) (3*(a^2*x+b^2*y+c^2*z))
      (3*(a*x^2+b*y^2+c*z^2)) (x^3+y^3+z^3) =
      L u v w^2-4*T u v w^3 := by
  dsimp only [disc, L, T]
  ring

def X (T L ξ : ℤ) : ℤ := T*ξ^2+L*ξ+T^2
def Y (T L ξ : ℤ) : ℤ := -(L*ξ^3+6*T^2*ξ^2+3*T*L*ξ+L^2-2*T^3)

theorem covariant {T L n ξ η : ℤ} (h : ξ^3-3*T*ξ-L+n*η^3=0) :
    Y T L ξ^2-4*X T L ξ^3-n^2*(L^2-4*T^3)*η^6=0 := by
  unfold Y X
  linear_combination (L^2-4*T^3)*(ξ^3-3*T*ξ-L-n*η^3)*h

def H (A p q : ℤ) : ℤ := p^2-3*A*q
def J (A p q r : ℤ) : ℤ := 27*A^2*r-9*A*p*q+2*p^3
def Z (A p q r : ℤ) : ℤ :=
  243*A^3*r^2-135*A^2*p*q*r+18*A^2*q^3+27*A*p^3*r-p^4*q

def coeff (n d p q r X Y η : ℤ) : ℤ :=
  let A := n*d^3
  n*η*((H A p q*η^3-6*d^2*X*η)*J A p q r-9*d^3*H A p q*Y)

def main (n d p q r X Y η : ℤ) : ℤ :=
  let A := n*d^3
  (-6)*d*H A p q*X^2 + 6*n*d^2*(p^2*q-6*A*q^2+9*A*p*r)*X*η^2 +
    (p^3-27*A^2*r)*Y*η+n*Z A p q r*η^4

def denom (n d p q r X Y η : ℤ) : ℤ :=
  let A := n*d^3
  2*H A p q^2*X*η^2-6*d^2*H A p q*X^2-d*J A p q r*Y*η+9*n^2*d^4*disc A p q r*η^4

set_option maxHeartbeats 12000000 in
theorem inverse (n d p q r X Y η : ℤ) :
    let A := n*d^3
    let h := H A p q
    let D := disc A p q r
    form A p q r (main n d p q r X Y η) (coeff n d p q r X Y η) -
      n*(denom n d p q r X Y η)^3 =
    2*n*η^2*((h^3-27*A^2*D)*η^2-9*d^2*h^2*X)^2*(Y^2-4*X^3-n^2*D*η^6) := by
  dsimp only [form, main, coeff, denom, H, J, Z, disc]
  ring

theorem value {n d p q r t l ξ η : ℤ}
    (hd : disc (n*d^3) p q r = l^2-4*t^3)
    (he : ξ^3-3*t*ξ-l+n*η^3=0) :
    let x := X t l ξ
    let y := Y t l ξ
    form (n*d^3) p q r (main n d p q r x y η) (coeff n d p q r x y η)
      = n*(denom n d p q r x y η)^3 := by
  have h := inverse n d p q r (X t l ξ) (Y t l ξ) η
  dsimp only at h ⊢
  rw [hd, covariant he, mul_zero] at h
  exact sub_eq_zero.mp h

theorem transfer {a b c x y z n d s t D : ℤ}
    (hv : a^3+b^3+c^3=n*d^3)
    (hf : form (n*d^3) (3*(a^2*x+b^2*y+c^2*z))
      (3*(a*x^2+b*y^2+c*z^2)) (x^3+y^3+z^3) s t = n*D^3)
    (hd : D ≠ 0) (hx : D ∣ s*a+t*x) (hy : D ∣ s*b+t*y)
    (hz : D ∣ s*c+t*z) :
    ∃ i j k : ℤ, i^3+j^3+k^3=n := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  obtain ⟨k,hk⟩ := hz
  refine ⟨i,j,k,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 hd)
  have h : (s*a+t*x)^3+(s*b+t*y)^3+(s*c+t*z)^3=n*D^3 := by
    unfold form at hf
    linear_combination hf+s^3*hv
  rw [hi,hj,hk] at h
  linear_combination h

#print axioms det_spectral
#print axioms discr
#print axioms covariant
#print axioms inverse
#print axioms value
#print axioms transfer
end ThreeCubesResearch.RaySufficiency.Param
