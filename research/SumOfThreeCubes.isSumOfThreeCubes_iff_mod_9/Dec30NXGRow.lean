import Dec30NXGTake

/-! A primitive toric point with simultaneous local conditions at every power of three and the level. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Rotation

def A (t f : ℤ) := w t^3*(K t*f^2)
def B (g : ℤ) := 27*g^2
def C (t f g : ℤ) := -27*K t^2*f*g
def D (t f g : ℤ) := -9*w t*K t*f*g

variable {t f g : ℤ} {k : ℕ}

theorem State.row (p : State t f g k) :
    Row (w t) (A t f) (B g) (C t f g) (D t f g) := by
  constructor
  · have q := p.form
    unfold Form at q
    unfold A B C
    linear_combination q
  unfold A B C D
  ring

theorem State.primitive (p : State t f g k) : Primitive (A t f) (B g) (C t f g) := by
  obtain ⟨v,hv⟩ := p.link
  obtain ⟨u,hu⟩ := p.last
  have i : IsCoprime (9*g) (w t) := by
    rw [show 9*g=((3:ℤ)^k)^3+(u+v)*w t by linear_combination hv+hu]
    exact (cp t).pow_left.pow_left.add_mul_right_left _
  have j : IsCoprime g (w t) := i.of_isCoprime_of_dvd_left (dvd_mul_left _ _)
  have e : IsCoprime (B g) (w t) := by
    have r : IsCoprime 27 (w t) := by simpa using (cp t).pow_left (m:=3)
    exact r.mul_left j.pow_left
  obtain ⟨a,b,e⟩ := e
  exact ⟨b,a+b,b,by linear_combination e+b*p.row.level⟩

theorem State.tame (p : State t f g k) :
    Local (w t) (3*A t f) ∧ Local (w t) (3*B g) ∧ Local (w t) (3*C t f g) := by
  have i : Local (w t) f := away_cube p.last (cp t).pow_left (cp t)
  have e : w t ∣ 9*g-((3:ℤ)^k)^3 := by
    rw [show 9*g-((3:ℤ)^k)^3=(9*g-f)+(f-((3:ℤ)^k)^3) by ring]
    exact dvd_add p.link p.last
  have j := away_cube e (cp t).pow_left (cp t)
  have l : Local (w t) (3*K t) := away ⟨w t-1,by linear_combination threeK t⟩ (cp t)
  refine ⟨?_,?_,?_⟩
  · rw [show 3*A t f=(w t)^3*(3*K t*(f*f)) by unfold A;ring]
    exact (l.mul (i.mul i)).scale _
  · rw [show 3*B g=(9*g)*(9*g) by unfold B;ring]
    exact j.mul j
  rw [show 3*C t f g= -((3*K t)*(3*K t)*(f*(9*g))) by unfold C;ring]
  exact ((l.mul l).mul (i.mul j)).neg

theorem State.ram (p : State t f g k) (h : 9 ∣ g-1) :
    Local 3 (A t f) ∧ Local 3 (B g) ∧ Local 3 (C t f g) := by
  have i := three p.one
  have j := three h
  have l : Local 3 (K t) := three ⟨3*t^2-t,by unfold K;ring⟩
  refine ⟨?_,?_,?_⟩
  · unfold A
    rw [sq f]
    exact (l.mul (i.mul i)).scale _
  · rw [show B g=3^3*(g*g) by unfold B;ring]
    exact (j.mul j).scale _
  rw [show C t f g=(-3)^3*(K t*K t*(f*g)) by unfold C;ring]
  exact ((l.mul l).mul (i.mul j)).scale _

#print axioms State.row
#print axioms State.primitive
#print axioms State.tame
#print axioms State.ram
end Toric.Rotation

end ThreeCubesResearch.NX
