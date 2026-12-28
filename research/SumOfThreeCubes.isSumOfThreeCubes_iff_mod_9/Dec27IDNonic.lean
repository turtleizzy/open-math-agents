import Dec27IDTraceMultiplier

/-! Degree-three coordinates and their common nonic form. -/

namespace ThreeCubesResearch.IDTraceNorm

noncomputable section

def Z (x y : ℤ) := (x-y)*(2*x+y)*(x+2*y)
def C (a b : ℤ) := (a-2*b)*(a+b)*(2*a-b)
def D (a b : ℤ) := a*b*(a-b)

def t₀ (a b x y : ℤ) := P (A a b x y) (B a b x y) - P x y
def k₀ (a b x y : ℤ) := 2*(m a b-1)*q x y
def G (a b x y : ℤ) := 3*R (t₀ a b x y) (k₀ a b x y*x) (k₀ a b x y*y)

theorem rep (a b x y : ℤ) :
    2*P (A a b x y) (B a b x y)=C a b*P x y-D a b*Z x y ∧
    27*(P x y)^2+(Z x y)^2=4*(q x y)^3 ∧
    (C a b)^2+27*(D a b)^2=4*(m a b)^3 := by
  unfold P A B C D Z m q
  constructor
  · ring
  · constructor <;> ring

theorem transformed (a b x y : ℤ) :
    let t:=t₀ a b x y
    let k:=k₀ a b x y
    F (t+k*x) (t+k*y) (t-k*(x+y))=G a b x y ∧
    F (t+k*A a b x y) (t+k*B a b x y) (t-k*(A a b x y+B a b x y))=G a b x y := by
  have he : aligned 1 (k₀ a b x y) (t₀ a b x y) a b x y := by
    unfold aligned t₀ k₀ P
    ring
  have h := he.transfer
  rw [one_mul,one_pow,one_mul] at h
  dsimp only
  rw [←h,mul_add _ x y,←sub_sub,center]
  exact ⟨rfl,rfl⟩

def W (a b p r : ℤ) := (C a b-2)*p-D a b*r
def H (a b p r : ℤ) :=
  let w:=W a b p r
  let t:=m a b-1
  w^3+8*t^2*(w-2*t*p)*(27*p^2+r^2)

theorem quotient (a b x y : ℤ) : 8*G a b x y=3*H a b (P x y) (Z x y) := by
  have e : W a b (P x y) (Z x y)=2*t₀ a b x y := by
    unfold W t₀
    linear_combination -(rep a b x y).1
  have i : ∀ t k : ℤ, R t (k*x) (k*y)=t^3+2*t*k^2*q x y-k^3*P x y := by
    intro t k
    unfold R q P
    ring
  unfold H G
  dsimp only
  rw [e,(rep a b x y).2.1,i]
  unfold k₀
  ring

theorem boundary (h r s : ℤ) :
    F (h*s-h^3*r) 1 (h^3*r-1)=h^3*(s^3+3*r*(1-h*s)*(1+h*s-h^3*r)) := by
  unfold F
  ring

theorem action (a b c t k x y : ℤ) (e : a+b+3*c=1) :
    act (a+c) (b+c) c (t+k*x) (t+k*y) (t-k*(x+y)) = t+k*A a b x y ∧
    act (a+c) (b+c) c (t+k*y) (t-k*(x+y)) (t+k*x) = t+k*B a b x y ∧
    act (a+c) (b+c) c (t-k*(x+y)) (t+k*x) (t+k*y) = t-k*(A a b x y+B a b x y) := by
  unfold act A B
  constructor
  · linear_combination t*e
  · constructor <;> linear_combination t*e

#print axioms quotient
#print axioms transformed
#print axioms boundary
#print axioms action
end
end ThreeCubesResearch.IDTraceNorm
