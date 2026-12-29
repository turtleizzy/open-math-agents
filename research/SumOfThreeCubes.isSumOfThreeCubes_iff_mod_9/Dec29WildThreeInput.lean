import Dec29WildThreeIdentity

/-! Explicit polynomials making the auxiliary form a multiple of 81. -/
namespace ThreeCubesResearch.WildThree

variable {S : Type*} [CommRing S]

def condition (h y r f : S) :=
  y*(L h*(f^3-1)-M h*h^2*f-K h*h^4*f^2)-h^3*r

theorem sufficient {h y r f : S} (h3 : 3 ∣ condition h y r f) :
    81 ∣ form (A h y r f) (B h y r f) (V h y r f) := by
  obtain ⟨u, hu⟩ := h3
  let v := y*u+3*h^3*y*r+4*r^2-M h*h^2*y^2*f-K h*h^4*y^2*f^2
  have hv : D h y r f + L h*y^2*f^3 = 3*v := by
    unfold D v
    unfold condition at hu
    linear_combination y*hu
  rw [stage]
  refine ⟨L h^2 * (4*h^6*y*v + (4*h^6*y+E h y r f)*D h y r f), ?_⟩
  unfold B
  linear_combination 108 * L h^2 * h^6 * y * hv

def f (t : S) := 1 + t^2
def h (t : S) := t^3 * f t
def y (t : S) := f t^3
def r (t : S) := t^3*((2+3*h t^2)*f t^2-M (h t)-K (h t)*f t^6)

theorem input (t : S) : 3 ∣ condition (h t) (y t) (r t) (f t) := by
  refine ⟨t^2 * f t * y t * (L (h t)-M (h t)*t^6), ?_⟩
  have h1 : L (h t) - M (h t) = h t^2*(2+3*h t^2) := by
    unfold L M K
    ring
  have h2 : f t^3 - 1 - t^6 = 3*t^2*f t := by unfold f; ring
  unfold condition r y
  generalize eqK : K (h t) = k
  generalize eqM : M (h t) = m at h1 ⊢
  generalize eqL : L (h t) = l at h1 ⊢
  unfold h at h1 ⊢
  linear_combination f t^3 * ((l-m*t^6)*h2+t^6*h1)

def a (t : S) := A (h t) (y t) (r t) (f t)
def b (t : S) := B (h t) (y t) (r t) (f t)
def v (t : S) := V (h t) (y t) (r t) (f t)

theorem divisible (t : S) : 81 ∣ form (a t) (b t) (v t) :=
  sufficient (input t)

#print axioms divisible

end ThreeCubesResearch.WildThree
