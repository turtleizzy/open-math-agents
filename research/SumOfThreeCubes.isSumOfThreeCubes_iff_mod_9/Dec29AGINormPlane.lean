import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
A local obstruction to prescribing both the Eisenstein norm coefficients
and the norm of a scalar linear combination in the pure cubic field.
-/
namespace ThreeCubesResearch.AGI.NormPlane

def norm {R : Type*} [CommRing R] (u a b c : R) :=
  a^3+3*u*b^3+9*u^2*c^3-9*u*a*b*c

def X (u a b c d : ℤ) :=
  d^3-3*a*d^2+3*norm u a b c

def Y (u a b c d : ℤ) :=
  3*a*d^2-9*(a^2-3*u*b*c)*d+6*norm u a b c

def B (u a b c : ℤ) := a^2-u*b*c
def C (u a b c : ℤ) := 3*a^3+9*u*b^3+u^2*c^3-9*u*a*b*c

section Expansion
variable {R : Type*} [CommRing R]

theorem expand (u a b c d v : R) :
    norm u (d+v*a) (v*b) (v*c) =
    d^3+3*a*d^2*v+3*(a^2-3*u*b*c)*d*v^2+norm u a b c*v^3 := by
  unfold norm
  ring

theorem eisenstein (u a b c d w : R) (hw : w^2+w+1=0) :
    norm u (d+(w-1)*a) ((w-1)*b) ((w-1)*c) =
    d^3-3*a*d^2+3*norm u a b c+
       w*(3*a*d^2-9*(a^2-3*u*b*c)*d+6*norm u a b c) := by
  rw [expand]
  linear_combination (3*(a^2-3*u*b*c)*d+(w-4)*norm u a b c)*hw
end Expansion

private theorem p3 : Prime (3:ℤ) :=
  Nat.prime_iff_prime_int.mp Nat.prime_three

private theorem of_nine {a b : ℤ} (ha : ¬ 3 ∣ a) (h : 9 ∣ a*b) :
    9 ∣ b := by
  have hh := (p3.dvd_or_dvd (show 3 ∣ a*b by omega)).resolve_left ha
  obtain ⟨k,rfl⟩ := hh
  rw [show a*(3*k)=3*(a*k) by ring] at h
  have := (p3.dvd_or_dvd (show 3 ∣ a*k by omega)).resolve_left ha
  omega

theorem slope {u a b c d x y : ℤ}
    (hu : ¬ 3 ∣ u) (hy : ¬ 3 ∣ y) (hs : ¬ 3 ∣ x+y)
    (prim : 3 ∣ a → 3 ∣ b → 3 ∣ c → 3 ∣ d → False)
    (rel : y*X u a b c d=x*Y u a b c d) :
    ∃ A D E : ℤ, a=3*A ∧ b=3*D ∧ d=3*E ∧ ¬ 3 ∣ E ∧ ¬ 3 ∣ c := by
  unfold X Y at rel
  have d3 : 3 ∣ d := by
    have div : 3 ∣ y*d^3 := by
      refine ⟨x*(a*d^2-3*(a^2-3*u*b*c)*d+2*norm u a b c)+
                  y*(a*d^2-norm u a b c),?_⟩
      linear_combination rel
    exact p3.dvd_of_dvd_pow ((p3.dvd_or_dvd div).resolve_left hy)
  obtain ⟨E,rfl⟩ := d3
  have hh : 9 ∣ norm u a b c := by
    apply of_nine (show ¬ 3 ∣ y-2*x by omega)
    refine ⟨x*(a*E^2-(a^2-3*u*b*c)*E)+y*(a*E^2-E^3),?_⟩
    apply mul_left_cancel₀ (show (3:ℤ)≠0 by norm_num)
    linear_combination rel
  obtain ⟨j,hj⟩ := hh
  unfold norm at hj
  have a3 : 3 ∣ a^3 :=
    ⟨3*j-u*b^3-3*u^2*c^3+3*u*a*b*c,by linear_combination hj⟩
  obtain ⟨A,rfl⟩ := p3.dvd_of_dvd_pow a3
  have b3 : 3 ∣ u*b^3 := by
    refine ⟨j-3*A^3-u^2*c^3+3*u*A*b*c,?_⟩
    apply mul_left_cancel₀ (show (3:ℤ)≠0 by norm_num)
    linear_combination hj
  obtain ⟨D,rfl⟩ := p3.dvd_of_dvd_pow ((p3.dvd_or_dvd b3).resolve_left hu)
  have hc : ¬ 3 ∣ c :=
    fun h => prim (dvd_mul_right 3 A) (dvd_mul_right 3 D) h (dvd_mul_right 3 E)
  refine ⟨A,D,E,rfl,rfl,rfl,?_,hc⟩
  rintro ⟨v,rfl⟩
  have div : 3 ∣ (y-2*x)*(u^2*c^3) := by
    refine ⟨x*(9*A*v^2-9*B u A D c*v + 2*(A^3+3*u*D^3-3*u*A*D*c))+
      y*(9*A*v^2-9*v^3-(A^3+3*u*D^3-3*u*A*D*c)),?_⟩
    apply mul_left_cancel₀ (show (27:ℤ)≠0 by norm_num)
    unfold norm at rel
    unfold B
    linear_combination rel
  have div' := (p3.dvd_or_dvd div).resolve_left (show ¬ 3 ∣ y-2*x by omega)
  rcases p3.dvd_or_dvd div' with h|h
  · exact hu (p3.dvd_of_dvd_pow h)
  · exact hc (p3.dvd_of_dvd_pow h)

theorem scaled (u a b c d : ℤ) :
    X u (3*a) (3*b) c (3*d) + Y u (3*a) (3*b) c (3*d) =
      27*(d^3-9*d*B u a b c+3*C u a b c) := by
  unfold X Y B C norm
  ring

theorem scalar (u a b c d m h : ℤ) :
    norm u (3*d*m+3*h*a) (3*h*b) (h*c) =
      9*(3*m^3*d^3+9*m^2*h*d^2*a+9*m*h^2*d*B u a b c+h^3*C u a b c) := by
  unfold norm B C
  ring

theorem impossible {u a b c d m h r : ℤ}
    (hu : ¬ 3 ∣ u) (hc : ¬ 3 ∣ c) (hd : ¬ 3 ∣ d)
    (prim : 3 ∣ m → 3 ∣ h → 3 ∣ r → False) :
    3*r^3*(d^3-9*d*B u a b c+3*C u a b c) ≠
      3*m^3*d^3+9*m^2*h*d^2*a+9*m*h^2*d*B u a b c+h^3*C u a b c := by
  intro eq
  have hC : ¬ 3 ∣ C u a b c := by
    rintro ⟨z,hz⟩
    unfold C at hz
    have div : 3 ∣ u^2*c^3 := ⟨z-a^3-3*u*b^3+3*u*a*b*c,by linear_combination hz⟩
    rcases p3.dvd_or_dvd div with h|h
    · exact hu (p3.dvd_of_dvd_pow h)
    · exact hc (p3.dvd_of_dvd_pow h)
  have div : 3 ∣ h^3*C u a b c := by
    refine ⟨r^3*(d^3-9*d*B u a b c+3*C u a b c)-m^3*d^3-
      3*m^2*h*d^2*a-3*m*h^2*d*B u a b c,?_⟩
    linear_combination -eq
  obtain ⟨k,rfl⟩ := p3.dvd_of_dvd_pow ((p3.dvd_or_dvd div).resolve_right hC)
  have div' : 3 ∣ (r-m)^3*d^3 := by
    refine ⟨(-r^2*m+r*m^2)*d^3+3*m^2*k*d^2*a+9*m*k^2*d*B u a b c+
      3*k^3*C u a b c+3*r^3*d*B u a b c-r^3*C u a b c,?_⟩
    apply mul_left_cancel₀ (show (3:ℤ)≠0 by norm_num)
    linear_combination eq
  have hsub := p3.dvd_of_dvd_pow ((p3.dvd_or_dvd div').resolve_right
    (fun h => hd (p3.dvd_of_dvd_pow h)))
  have hr : ¬ 3 ∣ r :=
    fun h => prim (by omega) (dvd_mul_right 3 k) h
  obtain ⟨j,hj⟩ := hsub
  have em : m=r-3*j := by omega
  subst m
  have div'' : 3 ∣ r^3*C u a b c := by
    refine ⟨((r-3*j)^2*k*d^2*a+3*(r-3*j)*k^2*d*B u a b c+
      k^3*C u a b c+r^3*d*B u a b c+(-r^2*j+3*r*j^2-3*j^3)*d^3),?_⟩
    apply mul_left_cancel₀ (show (9:ℤ)≠0 by norm_num)
    linear_combination eq
  exact hr (p3.dvd_of_dvd_pow ((p3.dvd_or_dvd div'').resolve_right hC))

#print axioms expand
#print axioms eisenstein
#print axioms slope
#print axioms scaled
#print axioms scalar
#print axioms impossible
end ThreeCubesResearch.AGI.NormPlane
