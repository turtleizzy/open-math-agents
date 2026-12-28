import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! An explicit principal lattice in the cubic order with basis 1, θ, η,
θ³ = 1+9d, 3η = 1+θ+θ². We use coordinates, including at split levels. -/

namespace ThreeCubesResearch.Dec27GE.Principal

structure V where
  x : ℤ
  y : ℤ
  z : ℤ

theorem ext {a b : V} (hx : a.x=b.x) (hy : a.y=b.y) (hz : a.z=b.z) :
    a=b := by
  cases a
  cases b
  simp_all

def eval (a : V) := a.x+a.y+a.z

def sc (n : ℤ) (a : V) : V := ⟨n*a.x,n*a.y,n*a.z⟩

def prod (d : ℤ) (a b : V) : V :=
  ⟨a.x*b.x-a.y*b.y+3*d*(a.y*b.z+a.z*b.y)+2*d*a.z*b.z,
   a.x*b.y+a.y*b.x-a.y*b.y+d*a.z*b.z,
   a.x*b.z+a.z*b.x+3*a.y*b.y+a.y*b.z+a.z*b.y+a.z*b.z⟩

def N (d : ℤ) (a : V) :=
    a.x^3+a.x^2*a.z-(1+9*d)*a.x*a.y*a.z-3*d*a.x*a.z^2+
    (1+9*d)*a.y^3+(1+9*d)*a.y^2*a.z+3*d^2*a.z^3

theorem assoc (d : ℤ) (a b c : V) :
    prod d (prod d a b) c = prod d a (prod d b c) := by
  apply ext <;> dsimp only [prod] <;> ring

theorem scale (d n : ℤ) (a b : V) :
    prod d a (sc n b) = sc n (prod d a b) := by
  apply ext <;> dsimp only [prod,sc] <;> ring

theorem eval_prod (d : ℤ) (a b : V) :
    eval (prod d a b) = eval a * eval b +
      3*d*(a.y*b.z+a.z*b.y+a.z*b.z) := by
  unfold eval
  dsimp only [prod]
  ring

theorem N_def (d : ℤ) (a : V) :
    let D := 1+9*d
    let X := 3*a.x+a.z
    let Y := 3*a.y+a.z
    27*N d a = X^3+D*Y^3+D^2*a.z^3-3*D*X*Y*a.z := by
  dsimp only [N]
  ring

set_option maxHeartbeats 1600000 in
theorem N_prod (d : ℤ) (a b : V) : N d (prod d a b) = N d a * N d b := by
  dsimp only [N,prod]
  ring

def h (n : ℤ) := 3*n^2+3*n-2
def d (n : ℤ) := n*h n
def S (n : ℤ) := 27*n^4+72*n^3+48*n^2-3*n-5

def alpha (n : ℤ) : V :=
  ⟨27*n^5+63*n^4+24*n^3-19*n^2-5*n+1,
   n*(3*n+4)*(3*n^2+n-1),
   9*n^3+15*n^2+4*n-1⟩

def p (n : ℤ) := 6*n^2+7*n-3
def q (n : ℤ) := -(n+2)

def beta (n : ℤ) : V := ⟨n*p n,n*q n,1-n⟩

theorem N_alpha (n : ℤ) : N (d n) (alpha n) = n := by
  dsimp only [N,alpha,d,h]
  ring

theorem N_beta (n : ℤ) : N (d n) (beta n) = n^2 := by
  dsimp only [N,beta,p,q,d,h]
  ring

theorem mult (n : ℤ) : prod (d n) (alpha n) (beta n) = ⟨n,0,0⟩ := by
  apply ext <;> dsimp only [prod,alpha,beta,p,q,d,h] <;> ring

theorem eval_alpha (n : ℤ) : eval (alpha n) = n*S n := by
  dsimp only [eval,alpha,S]
  ring

def quotient (n : ℤ) (a : V) (k : ℤ) : V :=
  ⟨p n*a.x-q n*a.y+3*h n*(n*q n*a.z+(1-n)*a.y)+2*h n*(1-n)*a.z,
   p n*a.y+q n*a.x-q n*a.y+h n*(1-n)*a.z,
   p n*a.z+3*q n*a.y+q n*a.z+(1-n)*k⟩

theorem beta_quotient {n k : ℤ} {a : V} (ha : eval a = n*k) :
    prod (d n) (beta n) a = sc n (quotient n a k) := by
  apply ext <;> dsimp only [prod,beta,d,sc,quotient]
  · ring
  · ring
  · unfold eval at ha
    linear_combination (1-n)*ha

set_option maxHeartbeats 1000000 in
theorem divide {n k : ℤ} {a : V} (ha : eval a = n*k) :
    prod (d n) (alpha n) (quotient n a k) = a := by
  have hz : a.z=n*k-a.x-a.y := by unfold eval at ha; linear_combination ha
  apply ext <;> dsimp only [prod,alpha,quotient,d,h,p,q] <;> rw [hz] <;> ring

theorem principal (n : ℤ) (a : V) :
    n ∣ eval a ↔ ∃ b : V, prod (d n) (alpha n) b = a := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨quotient n a k, divide hk⟩
  · rintro ⟨b,rfl⟩
    rw [eval_prod, eval_alpha]
    exact ⟨S n*eval b+3*h n*((alpha n).y*b.z+(alpha n).z*b.y+(alpha n).z*b.z),
           by unfold d; ring⟩

theorem normalized {n k : ℤ} {a : V} (ha : eval a = n*k) :
    N (d n) a = n*N (d n) (quotient n a k) := by
  conv_lhs => rw [← divide ha]
  rw [N_prod,N_alpha]

#print axioms assoc
#print axioms scale
#print axioms eval_prod
#print axioms N_def
#print axioms N_prod
#print axioms N_alpha
#print axioms N_beta
#print axioms mult
#print axioms eval_alpha
#print axioms beta_quotient
#print axioms divide
#print axioms principal
#print axioms normalized

end ThreeCubesResearch.Dec27GE.Principal
