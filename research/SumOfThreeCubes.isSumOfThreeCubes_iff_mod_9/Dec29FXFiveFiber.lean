import Dec29FXRecReduceSector

/-! Terminal divisors and the reverse normalized exchange of
Dec29FXRecFive.md. -/

namespace ThreeCubesResearch.FX.Rec

theorem from_divisor {n : ℤ} (hn : 1 < |n|) (k : ℕ) {a d : ℤ}
    (hd : |d|=1) (ha : a ∣ d^3 - (param n k).c) :
    ∃ P Q, Reaches n P k Q ∧ Q.x=a ∧ Q.y=d := by
  let b := param n k
  have t : d^2=1 := by rw [←sq_abs,hd,one_pow]
  have hp : IsCoprime b.c d := by
    exact ⟨0,d,by linear_combination t⟩
  have u : IsCoprime b.c a := by
    obtain ⟨x,y,z⟩ : IsCoprime b.c (d^3) := hp.pow_right
    obtain ⟨g,e⟩ : a ∣ d^3-b.c := ha
    exact ⟨x+y,y*g,by linear_combination z - y*e⟩
  obtain ⟨r,er⟩ : a ∣ d^3-b.c := ha
  let Q : Point ℤ := ⟨a,d,(b.r*a^2+r)*d⟩
  have z : Primitive (param n k) Q := by
    refine ⟨?_,u,hp⟩
    change b.r*a^3+d^3-b.c=(b.r*a^2+r)*d*a*d
    linear_combination er - (b.r*a^2+r)*a*t
  obtain ⟨P,h⟩ := reverse hn z
  exact ⟨P,Q,h,rfl,rfl⟩

namespace Five

variable {R : Type*} [CommRing R]
def step (P : Point R) := Coef.step (R:=R) ⟨1,-1⟩ P
def State (P : Point R) := Coef.On (R:=R) ⟨1,-1⟩ P
def swap (P : Point R) : Point R := ⟨P.y,P.x,P.l⟩

theorem next (P : Point R) (h : State P) : State (step P) := by
  have h' : Coef.On ⟨1,-1⟩ P := h
  have u := Coef.step_on h'
  rw [show (Coef.next (R:=R) ⟨1,-1⟩)=⟨1,-1⟩ by simp [Coef.next]] at u
  exact u

theorem inverse (P : Point R) (h : State P) :
    step (swap (step P)) = swap P := by
  have h' : Coef.On ⟨1,-1⟩ P := h
  have a := Coef.recover_x h'
  have b := Coef.recover_l h'
  simp only [Coef.next,neg_mul,one_mul,mul_neg,neg_neg] at a b
  change Point.mk P.y ((step P).l * P.y - 1 * (step P).y ^ 2)
    ((step P).l * ((step P).l * P.y - 1 * (step P).y ^ 2) -
      1 * (step P).y * P.y ^ 2) = Point.mk P.y P.x P.l
  have e : (step P).l*P.y - 1*(step P).y^2=P.x := by
    unfold step
    linear_combination a
  rw [e]
  congr 1
  unfold step
  linear_combination b

theorem normalized {x y l L A B r : R}
    (e : r*(A*x)^3+(B*y)^3+B^3=L*(A*x)*(B*y))
    (a : r*A^3=B^3) (g : L*A=B^2*l) (b : IsUnit B) :
    State ⟨x,y,l⟩ := by
  unfold State Coef.On
  simp only
  apply (b.pow 3).mul_right_cancel
  linear_combination e - x^3*a + B*x*y*g

#print axioms ThreeCubesResearch.FX.Rec.from_divisor
#print axioms inverse
#print axioms normalized

end Five
end ThreeCubesResearch.FX.Rec
