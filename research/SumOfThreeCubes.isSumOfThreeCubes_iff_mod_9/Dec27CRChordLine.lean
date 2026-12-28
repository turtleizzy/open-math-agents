import Dec27CRChordBase

/-! The three intersections, one integral and two with explicit
consecutive clearing denominators. -/
namespace ThreeCubesResearch.CubicReturn.Chord

structure Line where
  a : ℤ
  b : ℤ
  c : ℤ
  x : ℤ
  y : ℤ
  z : ℤ

namespace Line

def Hit (L : Line) (n p q : ℤ) : Prop :=
  (q*L.a+p*L.x)^3+(q*L.b+p*L.y)^3+(q*L.c+p*L.z)^3=n*q^3

def Clears (L : Line) (p q t : ℤ) : Prop :=
  q ∣ t*(q*L.a+p*L.x) ∧ q ∣ t*(q*L.b+p*L.y) ∧ q ∣ t*(q*L.c+p*L.z)

variable {L : Line} {p q t n : ℤ}

theorem Hit.rational (h : L.Hit n p q) (hq : q≠0) :
    ((L.a:ℚ)+(p:ℚ)/q*L.x)^3+((L.b:ℚ)+(p:ℚ)/q*L.y)^3+
      ((L.c:ℚ)+(p:ℚ)/q*L.z)^3=n := by
  unfold Hit at h
  have e := congrArg (Int.cast (R:=ℚ)) h
  push_cast at e
  field_simp
  linear_combination e

theorem clears :
    L.Clears p q t ↔ q∣t*p*L.x ∧ q∣t*p*L.y ∧ q∣t*p*L.z := by
  have one (a x : ℤ) : q∣t*(q*a+p*x) ↔ q∣t*p*x := by
    rw [show t*(q*a+p*x)=q*(t*a)+t*p*x by ring]
    exact dvd_add_right (dvd_mul_right q _)
  unfold Clears
  rw [one,one,one]

theorem own (L : Line) (p q : ℤ) : L.Clears p q q :=
  ⟨dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩

end Line

variable {s u h n x y c d m R : ℤ}

def line (n u x y c R : ℤ) : Line :=
  ⟨n*u,-n*u,n,x-R*u,y+R*u,c-R⟩

namespace Frame
variable (g : Frame s u h n x y c d m R)
include g

set_option maxHeartbeats 700000 in
theorem identity (p q : ℤ) :
    let L := line n u x y c R
    (q*L.a+p*L.x)^3+(q*L.b+p*L.y)^3+(q*L.c+p*L.z)^3-n*q^3=
      -n*(p-q)*(R*p-(R-3*m)*q)*((R-1)*p-(n+1)*q) := by
  dsimp [line]
  let a := q*n-p*R
  have eq : (q*(n*u)+p*(x-R*u))^3+(q*(-n*u)+p*(y+R*u))^3+
      (q*n+p*(c-R))^3=a^3+R*p^3+3*m*a*p*(a+p) := by
    unfold a
    linear_combination -p^3*g.large+3*(q*n-p*R)*p^2*g.second+3*(q*n-p*R)^2*p*g.first
  rw [eq]
  unfold a
  rw [g.level]
  ring

theorem hits :
    let L := line n u x y c R
    L.Hit n 1 1 ∧ L.Hit n (R-3*m) R ∧ L.Hit n (n+1) (R-1) := by
  dsimp only
  have hit (p q : ℤ) (he : p=q ∨ R*p=(R-3*m)*q ∨ (R-1)*p=(n+1)*q) :
      (line n u x y c R).Hit n p q := by
    unfold Line.Hit
    apply sub_eq_zero.mp
    rw [g.identity p q]
    rcases he with e|e|e <;> rw [e] <;> ring
  exact ⟨hit 1 1 (.inl rfl), hit _ _ (.inr (.inl (by ring))),
    hit _ _ (.inr (.inr (by ring)))⟩

theorem primitive_line :
    let L := line n u x y c R
    IsCoprime (L.a+L.x+(L.b+L.y)) (L.c+L.z) := by
  dsimp [line]
  rw [show n*u+(x-R*u)+(-n*u+(y+R*u))=s by linear_combination -g.sum,
    show n+(c-R)=c+(1-3*m) by linear_combination g.level]
  exact g.primitive

end Frame

#print axioms Line.Hit.rational
#print axioms Line.clears
#print axioms Line.own
#print axioms Frame.identity
#print axioms Frame.hits
#print axioms Frame.primitive_line

end ThreeCubesResearch.CubicReturn.Chord
