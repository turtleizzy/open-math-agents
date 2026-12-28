import Mathlib
import CubeDescentFamily

/-! Forcing an entire factor of the content of the secant polynomial. -/
namespace ThreeCubesResearch.ID.Flex
open CubeDescentFamily Polynomial

/-- Congruences on the two endpoints above one root of the level. -/
def Mark (m T d : ℤ) (P : Vector) : Prop :=
  m ∣ P 0-T*d ∧ m ∣ P 1+P 2

variable {m T n d e x y : ℤ}

private theorem eliminate {A B : ℤ} (h : IsCoprime m (d*y-e*x))
    (hp : m ∣ d*A+x*B) (hq : m ∣ e*A+y*B) : m ∣ A ∧ m ∣ B := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  constructor
  · apply h.dvd_of_dvd_mul_left
    exact ⟨y*i-x*j,by linear_combination y*hi-x*hj⟩
  · apply h.dvd_of_dvd_mul_left
    exact ⟨d*j-e*i,by linear_combination d*hj-e*hi⟩

theorem polar_mark {P Q : Vector} (hn : m ∣ T^3-n)
    (hp : Mark m T d P) (hq : Mark m T e Q) :
    m ∣ polar P Q-n*d^2*e := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := hp
  obtain ⟨⟨f,hf⟩,⟨g,hg⟩⟩ := hq
  refine ⟨a*d^2*e+b*(P 0+T*d)*Q 0+c*(P 1-P 2)*Q 1+f*(T*d)^2+g*P 2^2,?_⟩
  unfold polar
  linear_combination d^2*e*ha+(P 0+T*d)*Q 0*hb+(P 1-P 2)*Q 1*hc+(T*d)^2*hf+P 2^2*hg

theorem content {U V : Vector} (hn : m ∣ T^3-n)
    (hp : Mark m T d (clearedLine U V x d)) (hq : Mark m T e (clearedLine U V y e))
    (hg : IsCoprime m (d*y-e*x)) :
    m ∣ (linePolynomial n U V).content := by
  unfold Mark clearedLine at hp hq
  obtain ⟨h₀,hv⟩ := eliminate (A:=U 0-T) (B:=V 0) hg
    (by convert hp.1 using 1; ring) (by convert hq.1 using 1; ring)
  obtain ⟨h₁,hw⟩ := eliminate (A:=U 1+U 2) (B:=V 1+V 2) hg
    (by convert hp.2 using 1; ring) (by convert hq.2 using 1; ring)
  have hu : Mark m T 1 U := ⟨by simpa using h₀,h₁⟩
  have hv' : Mark m T 0 V := ⟨by simpa using hv,hw⟩
  have h3 : m ∣ total V := by simpa [total,polar,pow_succ] using polar_mark hn hv' hv'
  have h2 : m ∣ polar V U := by simpa using polar_mark hn hv' hu
  have h1 : m ∣ polar U V := by simpa using polar_mark hn hu hv'
  have h0 : m ∣ total U-n := by simpa [total,polar,pow_succ] using polar_mark hn hu hu
  rw [dvd_content_iff_C_dvd]
  unfold linePolynomial
  exact dvd_add (dvd_add (dvd_add
    (dvd_mul_of_dvd_left (map_dvd C h3) _)
    (dvd_mul_of_dvd_left (map_dvd C (dvd_mul_of_dvd_right h2 3)) _))
    (dvd_mul_of_dvd_left (map_dvd C (dvd_mul_of_dvd_right h1 3)) _)) (map_dvd C h0)

#print axioms polar_mark
#print axioms content

end ThreeCubesResearch.ID.Flex
