import Dec28GRReduce

/-!
Intervals without any integral norm points, between successive
rational points of controlled height. The proof uses the two signed
determinants with the adjacent rational witnesses.
-/

namespace ThreeCubesResearch.GRGap

variable {A h M R P s t g d L : ℤ}

structure Data (A h M R P : ℤ) : Prop where
  ha : 0<A
  hh : 0<h
  hm : M≠0
  hr : R=A*h^2+4*M
  hp : P=A*h^2+2*M
  large : 8*|M|≤A

structure On (A R M L s t : ℤ) : Prop where
  hl : 0<L
  hs : 0<s
  ht : 0≤t
  norm : R*s^2-A*t^2=4*M*L^2

theorem Data.sizes (a : Data A h M R P) :
    0<R ∧ 0<P ∧ A*h^2<2*P := by
  have t : A≤A*h^2 := by
    apply le_mul_of_one_le_right a.ha.le
    nlinarith only [a.hh]
  have b := a.large
  have c := a.ha
  rw [a.hr,a.hp]
  have := neg_le_abs M
  omega

theorem Data.unit (a : Data A h M R P) : P^2-A*R*h^2=4*M^2 := by
  rw [a.hr,a.hp]
  ring

theorem Data.first (a : Data A h M R P) : On A R M 1 1 h :=
  ⟨by decide,by decide,a.hh.le,by rw [a.hr];ring⟩

theorem Data.step (a : Data A h M R P) (b : On A R M L s t) :
    On A R M (2*|M| *L) (P*s+A*h*t) (P*t+R*h*s) := by
  have hM := abs_pos.mpr a.hm
  obtain ⟨hr,hp,_⟩ := a.sizes
  have hs := b.hs
  have ht := b.ht
  have hl := b.hl
  have ha := a.ha
  have hh := a.hh
  refine ⟨by positivity,by positivity,by positivity,?_⟩
  rw [mul_pow (2*|M|),mul_pow 2 |M|,sq_abs]
  linear_combination (R*s^2-A*t^2)*a.unit+4*M^2*b.norm

theorem Data.cross (a : Data A h M R P) (b : On A R M L s t)
    (c : On A R M 1 g d) :
    let u := g*t-d*s
    let v := g*(P*t+R*h*s)-d*(P*s+A*h*t)
    4*M^2*u^2-2*P*u*v+v^2=16*M^2*h^2*L^2 := by
  dsimp only
  linear_combination -(g*t-d*s)^2*a.unit+h^2*(R*g^2-A*d^2)*b.norm+
    4*M*h^2*L^2*c.norm

private theorem On.det (b : On A R M L s t) (c : On A R M 1 g d) :
    A*(g*t-d*s)*(g*t+d*s)=4*M*(s^2-(g*L)^2) := by
  linear_combination s^2*c.norm-g^2*b.norm

private theorem On.det_sign (a : 0<A) (b : On A R M L s t) (c : On A R M 1 g d)
    (hm : M≠0) :
    (g*L>s → M*(g*t-d*s)<0) ∧ (g*L<s → 0<M*(g*t-d*s)) := by
  have hs := b.hs
  have hl := b.hl
  have ht := b.ht
  have hg := c.hs
  have hd := c.ht
  have h₀ : M*(g*t-d*s)*(A*(g*t+d*s))=4*M^2*(s-g*L)*(s+g*L) := by
    linear_combination M*b.det c
  have h₁ : 0≤A*(g*t+d*s) := by positivity
  have h₂ : 0<4*M^2 := by positivity
  constructor
  · intro e
    apply neg_of_mul_neg_left _ h₁
    rw [h₀]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h₂ (sub_neg.mpr e)) (by positivity)
  · intro e
    apply pos_of_mul_pos_left _ h₁
    rw [h₀]
    exact mul_pos (mul_pos h₂ (sub_pos.mpr e)) (by positivity)

theorem Data.bracket (a : Data A h M R P) (b : On A R M L s t)
    (c : On A R M 1 g d) (bound : 16*M^2*L^2≤A) (start : s<g*L) :
    P*s+A*h*t≤g*(2*|M| *L) := by
  let u := g*t-d*s
  let v := g*(P*t+R*h*s)-d*(P*s+A*h*t)
  have eq : 4*M^2*u^2-2*P*u*v+v^2=16*M^2*h^2*L^2 := a.cross b c
  by_contra! e
  have h₁ : M*u<0 := (b.det_sign a.ha c a.hm).1 start
  have h₂ : 0<M*v := ((a.step b).det_sign a.ha c a.hm).2 e
  have h₃ : u*v<0 := by
    apply neg_of_mul_neg_right _ (sq_nonneg M)
    convert mul_neg_of_neg_of_pos h₁ h₂ using 1
    ring
  have h₄ := mul_le_mul_of_nonneg_left (show u*v≤-1 by omega) a.sizes.2.1.le
  have h₅ := mul_le_mul_of_nonneg_right bound (sq_nonneg h)
  nlinarith only [eq,h₄,h₅,a.sizes.2.2,sq_nonneg (M*u),sq_nonneg v]

#print axioms Data.step
#print axioms Data.cross
#print axioms Data.bracket

end ThreeCubesResearch.GRGap
