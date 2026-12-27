import Dec27BinaryFamily

/-! Specialize the binary identity to a sum of two cubes of linear forms. -/

namespace ThreeCubesResearch.BinaryFamily

variable {α : Type*} [CommRing α]

def det (x y p q : α) := p*y-q*x
def scale (x y p q G H : α) := -3*det x y p q*(x*H-y*G)

def offset (p q t : α) := 12*t*(t^3-8)*p+24*(t^3-2)*q

structure Split (n x y p q V R T W L : α) : Prop where
  v : V=x^3+n*p^3
  r : R=x^2*y+n*p^2*q
  s : T=x*y^2+n*p*q^2
  w : W=y^3+n*q^3
  l : L=n*det x y p q^3

variable {n x y p q V R T W L : α}

theorem Split.disc_eq (h : Split n x y p q V R T W L) : L^2=disc V R T W := by
  rw [h.v,h.r,h.s,h.w,h.l]
  unfold det disc mid left right
  ring

theorem Split.factor (h : Split n x y p q V R T W L) (G H : α) :
    54*(jac V R T W G H-L*form V R T W G H) = 4*n*scale x y p q G H^3 := by
  rw [h.v,h.r,h.s,h.w,h.l]
  unfold jac form scale mid left right det
  ring

theorem Split.identity (h : Split n x y p q V R T W L) (t : α) :
    let G := first V R T W t
    let H := second V R T W t
    pairNumerator V R T W L t^3+4*lastNumerator V R T W L t^3+root V R T W L t^2 =
      4*n*scale x y p q G H^3 := by
  exact (BinaryFamily.identity V R T W L t h.disc_eq).trans (h.factor _ _)

theorem Split.minors (h : Split n x y p q V R T W L) (t : α) :
    let C := 3*n*det x y p q^2*offset p q t
    coefX t*(mid V R T W+L)+2*coefY t*right R T W=y*C ∧
    2*coefX t*left V R T+coefY t*(mid V R T W-L)=x*C := by
  dsimp only
  rw [h.v,h.r,h.s,h.w,h.l]
  unfold coefX coefY mid left right offset det
  constructor <;> ring

theorem Split.values (h : Split n x y p q V R T W L) (t U z : α)
    (ha : 4*V-W=3*det x y p q*(x*U+y*z))
    (hb : first V R T W t*U+second V R T W t*z= -n*det x y p q*offset p q t) :
    let D := scale x y p q (first V R T W t) (second V R T W t)
    pairNumerator V R T W L t=D*U ∧ lastNumerator V R T W L t=D*z := by
  obtain ⟨h1,h2⟩ := h.minors t
  dsimp only
  unfold pairNumerator lastNumerator scale
  constructor
  · linear_combination -second V R T W t*ha-h1-3*det x y p q*y*hb
  · linear_combination first V R T W t*ha+h2+3*det x y p q*x*hb

#print axioms Split.identity
#print axioms Split.values

end ThreeCubesResearch.BinaryFamily
