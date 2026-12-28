import Mathlib

/-! Elementary identities for θ³ + A θ + B = 0. -/
namespace ThreeCubesResearch.ID.Order

variable {R : Type*} [CommRing R]

def norm (A B a b c : R) : R :=
  a^3-2*A*c*a^2+(A^2*c^2+A*b^2+3*B*b*c)*a+B^2*c^3-B*b^3-A*B*c^2*b

def u (A B a b c : R) : R := (a-A*c)^2+A*b^2+B*b*c
def v (B a b c : R) : R := -B*c^2-a*b
def w (A a b c : R) : R := A*c^2-a*c+b^2

theorem pell (A B j l : R) :
    norm A B j (-l) 1 = (j*l-B)^2-(j*l-B)*(A-j+l^2)*l+j*(A-j+l^2)^2 := by
  unfold norm
  ring

theorem pell_adj (A B j l : R) :
    u A B j (-l) 1=j^2-2*A*j+A^2+A*l^2-B*l ∧ v B j (-l) 1=j*l-B ∧
    w A j (-l) 1=A-j+l^2 := by
  unfold u v w
  constructor
  · ring
  constructor <;> ring

theorem adj_norm (A B a b c : R) :
    norm A B (u A B a b c) (v B a b c) (w A a b c) = norm A B a b c ^ 2 := by
  unfold norm u v w
  ring

theorem split_norm (A B a b c : R) :
    let r := -w A a b c
    let t := b^3+A*b*c^2+B*c^3
    4*norm A B a b c*c^3=(2*t+3*b*r)^2+(3*b^2+4*A*c^2+4*r)*r^2 := by
  dsimp only [norm,w]
  ring

theorem prime_coeff (A B a b c p : ℤ) (hp : Prime p)
    (hd : p ∣ norm A B a b c) (hnd : ¬p^2 ∣ norm A B a b c) :
    w A a b c ≠ 0 := by
  intro hw
  have he : norm A B a b c*c^3=(b^3+A*b*c^2+B*c^3)^2 := by
    have hs := split_norm A B a b c
    dsimp only at hs
    rw [hw] at hs
    apply mul_left_cancel₀ (by norm_num : (4:ℤ)≠0)
    linear_combination hs
  have ht : p ∣ b^3+A*b*c^2+B*c^3 := by
    apply hp.dvd_of_dvd_pow (n:=2)
    rw [← he]
    exact dvd_mul_of_dvd_left hd _
  have hc : p ∣ c := by
    by_contra hn
    obtain ⟨r,hr⟩ := hd
    have hpd : p^2 ∣ norm A B a b c*c^3 := he.symm ▸ pow_dvd_pow_of_dvd ht 2
    rw [hr, mul_assoc, sq] at hpd
    have hpr := (hp.dvd_mul.mp ((mul_dvd_mul_iff_left hp.ne_zero).mp hpd)).resolve_right
      (fun h => hn (hp.dvd_of_dvd_pow h))
    apply hnd
    rw [hr,sq]
    exact mul_dvd_mul_left _ hpr
  have hb : p ∣ b := by
    apply hp.dvd_of_dvd_pow (n:=2)
    unfold w at hw
    rw [show b^2=(a-A*c)*c by linear_combination hw]
    exact dvd_mul_of_dvd_right hc _
  have ha : p ∣ a := by
    apply hp.dvd_of_dvd_pow (n:=3)
    rw [show a^3=norm A B a b c+
      (2*A*a^2-A^2*c*a-3*B*b*a-B^2*c^2+A*B*c*b)*c+(B*b^2-A*b*a)*b by
        unfold norm; ring]
    exact dvd_add (dvd_add hd (dvd_mul_of_dvd_right hc _)) (dvd_mul_of_dvd_right hb _)
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  obtain ⟨z,rfl⟩ := hc
  exact hnd ⟨p*norm A B x y z,by unfold norm;ring⟩

#print axioms pell
#print axioms pell_adj
#print axioms adj_norm
#print axioms split_norm
#print axioms prime_coeff

end ThreeCubesResearch.ID.Order
