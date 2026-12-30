import Mathlib

/-! Integral coordinates from a rational root of the auxiliary cubic. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Root

structure Row (n x c A r B : ℤ) : Prop where
  bc : 0<c
  hb : 0<B
  cop : IsCoprime B r
  parity : A ≡ c [ZMOD 2]
  level : 4*n=4*x^3+c^3+3*c*A^2
  root : c*r^3+9*x*r*B^2+9*A*B^3=0

variable {n x c A r B v t : ℤ}

theorem of_triple {y z : ℤ} (hn : x^3+y^3+z^3=n)
    (hc : 0<y+z) (hb : 0<B) (hp : IsCoprime B r)
    (hr : (y+z)*r^3+9*x*r*B^2+9*(y-z)*B^3=0) :
    Row n x (y+z) (y-z) r B :=
  ⟨hc,hb,hp,Int.modEq_iff_dvd.mpr ⟨z,by ring⟩,by linear_combination -4*hn,hr⟩

theorem Row.swap (h : Row n x c A r B) : Row n x c (-A) (-r) B := by
  refine ⟨h.bc,h.hb,h.cop.neg_right,?_,by rw [neg_sq,h.level],?_⟩
  · exact (Int.modEq_iff_dvd.mpr (show (2:ℤ) ∣ A- -A from ⟨A,by ring⟩)).trans h.parity
  linear_combination -h.root

theorem Row.factor (h : Row n x c A r B) :
    ∃ v : ℤ, 0<v ∧ c=B^2*v ∧ v*r^3+9*x*r+9*A*B=0 := by
  have u : B^2 ∣ c*r^3 := ⟨-9*x*r-9*A*B,by linear_combination h.root⟩
  have cp : IsCoprime (B^2) (r^3) := h.cop.pow_left.pow_right
  obtain ⟨v,e⟩ := cp.dvd_of_dvd_mul_right u
  have hb := h.hb
  refine ⟨v,pos_of_mul_pos_right (show 0<B^2*v by rw [←e];exact h.bc) (sq_nonneg _),e,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hb.ne')
  rw [e] at h
  linear_combination h.root

theorem Row.translate (h : Row n x c A r B) (e : c=B^2*v)
    (hr : v*r^3+9*x*r+9*A*B=0) :
    ∃ t : ℤ, 3*t=3*x+v*r^2 ∧ 9*B*A=r*(2*r^2*v-9*t) ∧
      4*n-c^3=t^2*(t+3*x) ∧
      4*n=4*t^3+v*((B^3*v)^2-(r*t)^2) := by
  have db : (3:ℤ) ∣ v*r^3 := ⟨-3*x*r-3*A*B,by linear_combination hr⟩
  have dv : (3:ℤ) ∣ v*r^2 := by
    have p : Prime (3:ℤ) := by decide
    rcases p.dvd_or_dvd db with a|a
    · exact dvd_mul_of_dvd_left a _
    exact dvd_mul_of_dvd_right (dvd_pow (p.dvd_of_dvd_pow a) (by decide : (2:ℕ)≠0)) _
  obtain ⟨u,hu⟩ := dv
  let t := x+u
  have ht : 3*t=3*x+v*r^2 := by unfold t;omega
  have hh : 9*B*A=r*(2*r^2*v-9*t) := by linear_combination hr+3*r*ht
  have q : 4*n-c^3=t^2*(t+3*x) := by
    have hl := h.level
    rw [e] at hl ⊢
    rw [show t=(x+u) by rfl]
    have H : 9*B*A=r*(-9*x-3*u) := by linear_combination hr-r*hu
    have w := congrArg (fun j : ℤ => j^2) H
    apply mul_left_cancel₀ (show (27:ℤ)≠0 by decide)
    linear_combination 27*hl + v*w + (9*(3*x+u)^2)*hu
  refine ⟨t,ht,hh,q,?_⟩
  rw [e] at q
  linear_combination q - t^2*ht

#print axioms of_triple
#print axioms Row.factor
#print axioms Row.translate
end Root

end ThreeCubesResearch.NX
