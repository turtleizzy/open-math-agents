import Dec27IDCubic

/-! A necessary divisibility on the cubic row after eliminating the marking parameter. -/
namespace ThreeCubesResearch.IDCubic

private theorem monic {a b c d : ℤ} (hb : b≠0)
    (he : a^2=b*(a*c+b*d)) : b∣a := by
  let G := gcd a b
  let P := a/G
  let Q := b/G
  have nz : G≠0 := gcd_ne_zero_of_right hb
  have ha : a=G*P := (EuclideanDomain.mul_div_cancel' nz (gcd_dvd_left a b)).symm
  have hq : b=G*Q := (EuclideanDomain.mul_div_cancel' nz (gcd_dvd_right a b)).symm
  have cp : IsCoprime P Q := isCoprime_div_gcd_div_gcd hb
  have dv : Q∣P^2 := by
    refine ⟨P*c+Q*d,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    rw [ha,hq] at he
    linear_combination he
  rw [ha,hq]
  exact mul_dvd_mul_left _ (cp.symm.pow_right.isUnit_of_dvd dv).dvd

private def remOne (r g h s : ℤ) :=
  s*h*(-g^2+h*r)*(2*g^6+6*g^4*h*r+3*g^2*h^2*r^2+h^3*r^3)+
  g*(-g^2+h*r)*(-2*g^6-3*g^4*h*r+2*h^3*r^3)

private def remTwo (n r g h s : ℤ) :=
  s^2*h^5*I n r g*J n r h+
  s*h*(-2*g^10*n-2*g^8*h*n*r-2*g^7*h^3*n^2+2*g^7*r^3+7*g^6*h^2*n*r^2-
    2*g^5*h^4*n^2*r+2*g^5*h*r^4-2*g^4*h^6*n^3+g^4*h^3*n*r^3+
    4*g^3*h^5*n^2*r^2-7*g^3*h^2*r^5+3*g^2*h^7*n^3*r+2*g^2*h^4*n*r^4-
    4*g*h^6*n^2*r^3+g*h^3*r^6-h^5*n*r^5)-
  I n r g*(2*g^8-g^6*h*r+2*g^5*h^3*n-4*g^4*h^2*r^2-g^3*h^4*n*r+
    g^2*h^6*n^2+g^2*h^3*r^3-4*g*h^5*n*r^2+4*h^4*r^4)

def constraint (n r g h s : ℤ) :=
  quad (I n r g) (J n r h) r h (E n r g h) (C n r g h) (D n r g h)
    (U n r g h) (W n g h*s+K n r g h)

set_option maxHeartbeats 3000000 in
private theorem expansion (n r g h s : ℤ) :
    h^5*constraint n r g h s =
    (g^2-r*h)*I n r g*(W n g h*remOne r g h s-h^6*I n r g^2)+
    W n g h^2*remTwo n r g h s := by
  unfold constraint quad remOne remTwo U A B C D E W I J K
  ring

private theorem clear {w i m l h g x y : ℤ} (hw : w≠0)
    (hm : m*l=g^3*w-h^3*i)
    (eq : m*i*(w*x-h^6*i^2)+w^2*y=0) :
    w∣h^9*i^2 := by
  apply monic (c:=h^6*g^3*i+h^3*x) (d:= -h^9*(g^3*i*x+l*y)) hw
  linear_combination h^9*l*eq-h^9*i*(w*x-h^6*i^2)*hm

theorem constraint_support {n r g h s : ℤ} (hw : W n g h≠0)
    (hc : IsCoprime g h) (eq : constraint n r g h s=0) :
    W n g h ∣ I n r g^2 := by
  have c : IsCoprime (W n g h) h := by
    obtain ⟨u,v,hu⟩ := (show IsCoprime (g^3) h from hc.pow_left)
    refine ⟨u,v+u*n*h^2,?_⟩
    unfold W
    linear_combination hu
  have e := (expansion n r g h s).symm
  rw [eq,mul_zero] at e
  apply c.pow_right.dvd_of_dvd_mul_left
  exact clear hw (l:=g^4+g^2*h*r+h^2*r^2) (g:=g) (by unfold W I; ring) e

#print axioms constraint_support
end ThreeCubesResearch.IDCubic
