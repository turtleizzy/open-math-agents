import Dec30VTLift

/-! Selecting a progression of odd exponents of a Pell unit. -/
namespace ThreeCubesResearch.VT

open NX.Toric
open Pell.Solution₁

set_option maxHeartbeats 1800000

variable {d m : ℤ} (e : Pell.Solution₁ d)

theorem odd_shift (i : m∣d) (j : ℕ) :
    m∣(e^(2*j+1)).x-e.x ∧ m∣(e^(2*j+1)).y-(2*(j:ℤ)+1)*e.y := by
  induction j with
  | zero => simp
  | succ j ih =>
    let u := e^(2*j+1)
    obtain ⟨a,h⟩ := i
    obtain ⟨⟨b,k⟩,c,l⟩ := ih
    change u.x-e.x=_ at k
    change u.y-(2*(j:ℤ)+1)*e.y=_ at l
    rw [show 2*(j+1)+1=2*j+1+2 by omega,pow_add,sq e]
    push_cast
    change m ∣ (u*(e*e)).x-e.x ∧ m ∣ (u*(e*e)).y-_ *e.y
    simp only [x_mul,y_mul]
    refine ⟨⟨b+2*a*e.y*(u.x*e.y+u.y*e.x),?_⟩,
      ⟨c+2*b*e.x*e.y+2*a*e.y^2*(e.y+u.y),?_⟩⟩
    · linear_combination k + u.x*e.prop + 2*e.y*(u.x*e.y+u.y*e.x)*h
    linear_combination l+2*e.x*e.y*k+(2*e.y+u.y)*e.prop+2*e.y^2*(e.y+u.y)*h

theorem three_keep (i : 3∣e.x) (v : IsCoprime 3 e.y) (j : ℕ) :
    IsCoprime 3 (e^(2*j+1)).y := by
  induction j with
  | zero => simpa using v
  | succ j ih =>
    let u := e^(2*j+1)
    obtain ⟨a,h⟩ := i
    rw [show 2*(j+1)+1=2*j+1+2 by omega,pow_add,sq e]
    have y : (u*(e*e)).y= -u.y+3*(2*a*(u.x*e.y+u.y*e.x)) := by
      simp only [x_mul,y_mul]
      linear_combination -u.y*e.prop+2*(u.x*e.y+u.y*e.x)*h
    change IsCoprime 3 (u*(e*e)).y
    rw [y]
    exact ih.neg_right.add_mul_left_right _

theorem choose_odd {Y T : ℤ} (y : IsCoprime m Y) (a : IsCoprime m T) (z : m≠0) :
    ∃ j : ℕ, m ∣ (2*(j:ℤ)+1)*Y-T := by
  obtain ⟨i,t,v⟩ := y
  have q : T*t*Y-T=m*(-i*T) := by linear_combination T*v
  have g : IsCoprime m (T*t) := a.mul_right
    (show IsCoprime m t from ⟨i,Y,by linear_combination v⟩)
  obtain ⟨b,c,d⟩ := g
  let s := T*t
  let r := (s+1)*b
  have l : ∃ L : ℤ, s+m*r=2*L+1 := by
    let L := s-c*((s+1)*s/2)
    have ev : 2∣(s+1)*s := by
      rcases Int.even_or_odd s with h|h
      · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp h) _
      exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp (by simpa using h.add_odd (show Odd (1:ℤ) by decide))) _
    have u := Int.mul_ediv_cancel' ev
    refine ⟨L,?_⟩
    unfold r L
    change b*m+c*s=1 at d
    linear_combination (s+1)*d+c*u
  obtain ⟨L,j⟩ := l
  have e : m∣(2*(L%m)+1)*Y-T := by
    rw [Int.emod_def]
    refine ⟨-i*T+r*Y-2*(L/m)*Y,?_⟩
    change s*Y-T=m*(-i*T) at q
    linear_combination q-Y*j
  exact ⟨(L%m).toNat,by rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ z)]⟩

theorem select_odd {T : ℤ} (i : m∣d) (z : m≠0) (y : IsCoprime m e.y) (a : IsCoprime m T) :
    ∃ j : ℕ, ∀ k : ℕ, m ∣ (e^(2*(j+m.natAbs*k)+1)).x-e.x ∧
      m ∣ (e^(2*(j+m.natAbs*k)+1)).y-T := by
  obtain ⟨j,u,v⟩ := choose_odd y a z
  refine ⟨j,fun k => ?_⟩
  obtain ⟨b,g,h⟩ := odd_shift e i (j+m.natAbs*k)
  obtain ⟨r,l⟩ := (Int.dvd_natCast.mpr (dvd_refl m.natAbs) : m∣(m.natAbs:ℤ))
  refine ⟨b,g+u+2*r*k*e.y,?_⟩
  push_cast at h
  rw [Int.natCast_natAbs] at l
  linear_combination h+v+2*(k:ℤ)*e.y*l

theorem grows (p : 0< e.x) (q : 0< e.y) (j : ℕ) :
    0 < (e^j).x ∧ (j:ℤ) ≤ (e^j).y := by
  induction j with
  | zero => simp
  | succ j h =>
    refine ⟨x_pow_pos p _,?_⟩
    rw [pow_succ,y_mul]
    push_cast
    nlinarith [h.1,h.2]

#print axioms select_odd
#print axioms grows

end ThreeCubesResearch.VT
