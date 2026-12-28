import Dec27IDNonic

/-! The remaining point of the cyclic transfer, with explicit denominator. -/
namespace ThreeCubesResearch.IDTraceNorm

def e (a b : ℤ) := a-b-a^2+b^2
def f (a b : ℤ) := -b-2*a*b+b^2
def l (a b : ℤ) := 2*a-b+1
def third (a b X Y : ℤ) := (m a b-1)*X-l a b*(Y-X)

theorem line (a b t k x y : ℤ) :
    let u:=A a b x y
    let v:=B a b x y
    let r:=A (e a b) (f a b) x y
    let s:=B (e a b) (f a b) x y
    let d:=m a b-1
    third a b (t+k*x) (t+k*u)=d*t+k*r ∧
    third a b (t+k*y) (t+k*v)=d*t+k*s ∧
    third a b (t-k*(x+y)) (t-k*(u+v))=d*t-k*(r+s) := by
  dsimp [third,m,l,A,B,e,f]
  constructor
  · ring
  · constructor <;> ring

theorem third_polar (a b x y : ℤ) :
    P (A (e a b) (f a b) x y) (B (e a b) (f a b) x y) -
       (m a b-1)^3 * P x y =
      (m (e a b) (f a b)-(m a b-1)^2)*t₀ a b x y := by
  unfold t₀ P A B e f m
  ring

theorem third_level (a b x y : ℤ) :
    let t:=t₀ a b x y
    let k:=k₀ a b x y
    let u:=A a b x y
    let v:=B a b x y
    F (third a b (t+k*x) (t+k*u))
      (third a b (t+k*y) (t+k*v))
      (third a b (t-k*(x+y)) (t-k*(u+v))) =
        (m a b-1)^3 * G a b x y := by
  have j : ∀ t k r s : ℤ, F (t+k*r) (t+k*s) (t-k*(r+s)) =
       3*(t^3+2*t*k^2*q r s-k^3*P r s) := by
    intro t k r s
    unfold F q P; ring
  dsimp only
  obtain ⟨h₁,h₂,h₃⟩ := line a b (t₀ a b x y) (k₀ a b x y) x y
  rw [h₁,h₂,h₃,←(transformed a b x y).1,j,j,norm]
  unfold k₀
  linear_combination -3*(2*(m a b-1)*q x y)^3 * third_polar a b x y

theorem third_clear {h a b r s X Y : ℤ} (ha : a=h*r) (hb : b=h*s) :
    h∣ (m a b-1)*X-l a b*(h*Y-X) := by
  refine ⟨(h*m r s+2*r-s)*X-l a b*Y, ?_⟩
  rw [ha,hb]
  unfold m l
  ring

#print axioms third_level
#print axioms third_clear
end ThreeCubesResearch.IDTraceNorm
