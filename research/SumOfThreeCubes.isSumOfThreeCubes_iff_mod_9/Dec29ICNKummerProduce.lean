import Dec29ICNKummerPlane

/-! The arithmetic parameters separate into one cubic and one quartic
double cover. The theorem also works on a common quadratic twist. -/

namespace ThreeCubesResearch.ICN.Kummer

def Z (n r u : ℚ) := (n-r*u^2)^2-4*n*u*(r-u)^2
def R (n r k : ℚ) := k^3-4*A n r
def M (n r u k : ℚ) := 3*Z n r u+A n u*R n r k

theorem shift_J (n r u k : ℚ) (hk : k ≠ 0) :
    J (L n u ((r-u)/k)) (A n u/k-B u ((r-u)/k))=Z n r u/k^2 := by
  unfold J L A B Z
  field_simp
  ring

theorem shift_G (n r u k : ℚ) (hk : k ≠ 0) :
    G (L n u ((r-u)/k)) (C n u ((r-u)/k)) (A n u/k-B u ((r-u)/k))=
      (A n u)^2*R n r k/k^3 := by
  unfold G L C R A B
  field_simp
  ring

theorem shift_v {n r u k a : ℚ} (hk : k ≠ 0) (ha : a ≠ 0)
    (hm : a*M n r u k=3*k*Z n r u) :
    3*(Z n r u/k^2)*(A n u/a-A n u/k)=(A n u)^2*R n r k/k^3 := by
  unfold M at hm
  field_simp
  linear_combination -A n u*hm

theorem shift_y {k s z r a : ℚ} (hk : k ≠ 0)
    (hs : k^3*z*s^2=r) :
    (a*z*s/k)^2=(z/k^2)*(a^2*r/k^3) := by
  field_simp
  linear_combination a^2*z*hs

theorem produce {n r u k s a d : ℚ} (hk : k ≠ 0) (ha : a ≠ 0)
    (hA : A n u ≠ 0) (hZ : Z n r u ≠ 0)
    (hs : k^3*Z n r u*s^2=R n r k)
    (hm : a*M n r u k=3*k*Z n r u)
    (hd : 3*d=s*(A n u*(a+2*k)-3*a*u^2*(r-u))) :
    ((a+d)/2)^3+((a-d)/2)^3+(u+(r-u)/k*a)^3=n := by
  apply descend ha hA
  let t := (r-u)/k
  let l := L n u t
  let c := C n u t
  let w := A n u/k-B u t
  let y := A n u*Z n r u*s/k
  let v := A n u/a-B u t
  have hJ : J l w=Z n r u/k^2 := shift_J _ _ _ _ hk
  have hG : G l c w=(A n u)^2*R n r k/k^3 := shift_G _ _ _ _ hk
  have hy : y^2=J l w*G l c w := by
    rw [hJ,hG]
    exact shift_y hk hs
  have hw : 3*J l w*(v-w)=G l c w := by
    rw [hJ,hG]
    unfold v w
    rw [sub_sub_sub_cancel_right]
    exact shift_v hk ha hm
  have hv : 3*J l w*v=c-w^3 := by
    unfold J G at *
    linear_combination hw
  apply cover (show J l w ≠ 0 by rw [hJ]; exact div_ne_zero hZ (pow_ne_zero _ hk)) hy hv
  rw [hJ]
  unfold v w y t B
  field_simp
  linear_combination hd

#print axioms shift_J
#print axioms shift_G
#print axioms shift_v
#print axioms shift_y
#print axioms produce
end ThreeCubesResearch.ICN.Kummer
