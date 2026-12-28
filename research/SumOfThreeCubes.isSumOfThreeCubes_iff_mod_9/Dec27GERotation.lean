import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Denominator reduction by a rational rotation of a binary cubic. -/
namespace ThreeCubesResearch.Dec27GE.Rotation

def f (a b c d x y : ℤ) := a*x^3 + 3*b*x^2*y + 3*c*x*y^2 + d*y^3

theorem cube_divisibility (p h b c d a : ℤ) (h3 : IsCoprime p 3)
    (hb : p ∣ b) (ha : p^3 ∣ a)
    (hd : (b*c-a*d)^2-4*(b^2-a*c)*(c^2-b*d) = -3*h^2) :
    p^3 ∣ (b*c-a*d)^2-h^2 := by
  obtain ⟨u,rfl⟩ := hb
  obtain ⟨v,rfl⟩ := ha
  apply h3.pow_left.dvd_of_dvd_mul_left
  refine ⟨4*(p^3*v^2*d^2-3*p*u*v*c*d+v*c^3+u^3*d), ?_⟩
  linear_combination -hd

theorem turn (a b c d h : ℤ)
    (hd : (b*c-a*d)^2-4*(b^2-a*c)*(c^2-b*d) = -3*h^2) :
    f a b c d (b*c-a*d-h) (-2*(b^2-a*c)) = 8*a*h^3 := by
  unfold f
  linear_combination (-a^2*d + 3*a*b*c - 3*a*h - 2*b^3)*hd

theorem oriented (p n a b c d g l m t : ℤ)
    (hp : p ≠ 0) (hg : g ≠ 0)
    (ha : a=n*p^3) (hl : b^2-a*c=p^2*g*l) (hm : b*c-a*d=p*g*m)
    (hd : (b*c-a*d)^2-4*(b^2-a*c)*(c^2-b*d) = -3*(p*g*t)^2)
    (hor : 2*p ∣ m-t) :
    ∃ x : ℤ, f a b c d x (-l) = n*t^3 := by
  obtain ⟨x,hx⟩ := hor
  refine ⟨x, ?_⟩
  have h2 : (2:ℤ) ≠ 0 := by decide
  have hpg : 2*p^2*g ≠ 0 := mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 hp)) hg
  apply mul_left_cancel₀ (pow_ne_zero 3 hpg)
  calc
    _ = f a b c d ((2*p^2*g)*x) ((2*p^2*g)*(-l)) := by unfold f; ring
    _ = f a b c d (b*c-a*d-p*g*t) (-2*(b^2-a*c)) := by
      have hx' : (2*p^2*g)*x = b*c-a*d-p*g*t := by
        linear_combination -p*g*hx - hm
      rw [hl,hx']
      ring_nf
    _ = 8*a*(p*g*t)^3 := turn a b c d (p*g*t) hd
    _ = _ := by rw [ha]; ring

theorem half (m t l r : ℤ) (hd : m^2-4*l*r= -3*t^2) : 2 ∣ m-t := by
  apply Int.prime_two.dvd_of_dvd_pow (n := 2)
  refine ⟨2*l*r-m*t-t^2,?_⟩
  linear_combination hd

theorem descend (p n a b c d g l m r t : ℤ)
    (hp : Prime p) (h2 : IsCoprime p 2) (h3 : IsCoprime p 3)
    (hg : g ≠ 0) (hpg : IsCoprime p g)
    (ha : a=n*p^3) (hb : p ∣ b)
    (hl : b^2-a*c=p^2*g*l) (hm : b*c-a*d=p*g*m)
    (hr : c^2-b*d=g*r) (hd : m^2-4*l*r= -3*t^2) :
    ∃ x y : ℤ, f a b c d x y = n*t^3 := by
  have hδ : (b*c-a*d)^2-4*(b^2-a*c)*(c^2-b*d) = -3*(p*g*t)^2 := by
    rw [hl,hm,hr]
    linear_combination p^2*g^2*hd
  have ha' : p^3 ∣ a := by rw [ha]; exact dvd_mul_left ..
  have h := cube_divisibility p (p*g*t) b c d a h3 hb ha' hδ
  have hm' : p ∣ (m-t)*(m+t) := by
    apply (hpg.mul_right hpg).dvd_of_dvd_mul_left
    apply (mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)).mp
    rw [hm] at h
    rwa [show p^3=p^2*p by ring,
      show (p*g*m)^2-(p*g*t)^2=p^2*((g*g)*((m-t)*(m+t))) by ring] at h
  rcases hp.dvd_or_dvd hm' with h₁ | h₂
  · have hmt := h2.symm.mul_dvd (half m t l r hd) h₁
    obtain ⟨x,hx⟩ := oriented p n a b c d g l m t hp.ne_zero hg ha hl hm hδ hmt
    exact ⟨x,-l,hx⟩
  · have hd' : m^2-4*l*r= -3*(-t)^2 := by linear_combination hd
    have hmt := h2.symm.mul_dvd (half m (-t) l r hd') (by simpa using h₂)
    have hδ' : (b*c-a*d)^2-4*(b^2-a*c)*(c^2-b*d) = -3*(p*g*(-t))^2 := by
      linear_combination hδ
    obtain ⟨x,hx⟩ := oriented p n a b c d g l m (-t) hp.ne_zero hg ha hl hm hδ' hmt
    refine ⟨-x,l,?_⟩
    unfold f at *
    linear_combination -hx

theorem plane_lift (p n u v w i j k g l m r t : ℤ)
    (hp : Prime p) (h2 : IsCoprime p 2) (h3 : IsCoprime p 3)
    (hg : g ≠ 0) (hpg : IsCoprime p g)
    (ha : u^3+v^3+w^3=n*p^3)
    (hb : p ∣ u^2*i+v^2*j+w^2*k)
    (hl : (u^2*i+v^2*j+w^2*k)^2-(u^3+v^3+w^3)*(u*i^2+v*j^2+w*k^2)=p^2*g*l)
    (hm : (u^2*i+v^2*j+w^2*k)*(u*i^2+v*j^2+w*k^2)-(u^3+v^3+w^3)*(i^3+j^3+k^3)=p*g*m)
    (hr : (u*i^2+v*j^2+w*k^2)^2-(u^2*i+v^2*j+w^2*k)*(i^3+j^3+k^3)=g*r)
    (hd : m^2-4*l*r= -3*t^2) :
    ∃ X Y Z : ℤ, X^3+Y^3+Z^3=n*t^3 := by
  obtain ⟨x,y,hxy⟩ := descend p n _ _ _ _ g l m r t hp h2 h3 hg hpg ha hb hl hm hr hd
  refine ⟨x*u+y*i,x*v+y*j,x*w+y*k,?_⟩
  unfold f at hxy
  linear_combination hxy

end ThreeCubesResearch.Dec27GE.Rotation

#print axioms ThreeCubesResearch.Dec27GE.Rotation.cube_divisibility
#print axioms ThreeCubesResearch.Dec27GE.Rotation.turn
#print axioms ThreeCubesResearch.Dec27GE.Rotation.oriented
#print axioms ThreeCubesResearch.Dec27GE.Rotation.half
#print axioms ThreeCubesResearch.Dec27GE.Rotation.descend
#print axioms ThreeCubesResearch.Dec27GE.Rotation.plane_lift
