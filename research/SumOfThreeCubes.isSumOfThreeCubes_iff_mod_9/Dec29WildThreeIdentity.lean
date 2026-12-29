import Dec29WildOneCubes

/-! A polynomial template for testing higher powers of the uniformizer. -/
namespace ThreeCubesResearch.WildThree

variable {S : Type*} [CommRing S]

def form (a b v : S) := 4*(a^2*b+v^3)-3*b*(b-2*v)^2

def L (h : S) := (1+2*h^2)^2
def K (h : S) := 1+h^2
def M (h : S) := (K h)^2

def E (h y r f : S) := 8*h^3*r+4*M h*h^2*y*f+L h*y

def B (h y r f : S) := 16*h^6*y+3*E h y r f

def A (h y r f : S) := h^3*B h y r f+3*(L h*(2*h^3*y+3*r))

def V (h y r f : S) := -h^2*B h y r f+3*h^2*L h*y*f

def D (h y r f : S) :=
  8*h^3*y*r+12*r^2-4*M h*h^2*y^2*f-L h*y^2-4*K h*h^4*y^2*f^2

theorem expand (h b j w : S) :
    form (h^3*b+3*j) b (-h^2*b+3*w) =
    3*(b^2*(8*h^3*j-L h*b+12*M h*w)+12*b*(j^2-3*K h*w^2)+36*w^3) := by
  unfold form L M K
  ring

theorem stage (h y r f : S) :
    form (A h y r f) (B h y r f) (V h y r f) =
    27*L h^2*(B h y r f*D h y r f+4*h^6*L h*y^3*f^3) := by
  unfold A V
  rw [show 3*h^2*L h*y*f=3*(h^2*L h*y*f) by ring, expand]
  have he : 8*h^3*(L h*(2*h^3*y+3*r))-L h*B h y r f+
      12*M h*(h^2*L h*y*f) = -3*L h^2*y := by
    unfold B E
    ring
  rw [he]
  have hb : B h y r f = 16*h^6*y+3*E h y r f := rfl
  unfold D
  unfold E at hb
  linear_combination -9 * L h^2 * B h y r f * y * hb

#print axioms stage

end ThreeCubesResearch.WildThree
