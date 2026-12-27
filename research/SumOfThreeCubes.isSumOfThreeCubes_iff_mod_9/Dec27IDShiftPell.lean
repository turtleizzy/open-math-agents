import Dec27IDShiftBasis
import CubicGapPell

/-! Integral Pell motions of the auxiliary norm surface. -/
namespace ThreeCubesResearch.IDShift
open NormGrid

def disc (n t x y z : ℤ) := (y+z)*(n*t-x)
def marker (n r s t x : ℤ) := x^2-n^2*t^2+n*r*s

variable {n r s t x y z D L Y M H a b h u : ℤ}

private theorem sign (hb : 0<b) (ha : b<a) (hD : 0<D) (hne : L≠0 ∨ Y≠0) :
    ∃ k : ℤ, (k=b ∨ k= -b) ∧ b≤ |(a-1)*L+D*k*Y| := by
  have bound : b≤ |(a-1)*L| ∨ b≤ |D*b*Y| := by
    rcases hne with e|e
    · left;rw [abs_mul,abs_of_pos (show 0<a-1 by omega)]
      nlinarith [Int.one_le_abs e]
    · right;rw [abs_mul,abs_of_pos (mul_pos hD hb)]
      have hdb : b ≤ D*b := le_mul_of_one_le_left hb.le (by omega)
      exact hdb.trans (le_mul_of_one_le_right (by positivity) (Int.one_le_abs e))
  by_cases e : b≤ |(a-1)*L+D*b*Y|
  · exact ⟨b,Or.inl rfl,e⟩
  refine ⟨-b,Or.inr rfl,?_⟩
  rw [show D*(-b)*Y= -(D*b*Y) by ring]
  simp only [abs_eq_max_neg] at bound e ⊢
  omega

theorem pell_parameters (hn : n≠0) (hd : x-n*t≠0)
    (hD : 0<D) (hs : ¬IsSquare D) (hne : L≠0 ∨ Y≠0)
    (hm : M≠0) (H : ℤ) :
    ∃ h u a b : ℤ, M∣h ∧ M∣u ∧ H< |h| ∧ a^2-D*b^2=1 ∧
      L+2*(x-n*t)*n*h=a*L+D*b*Y ∧ Y+2*u=b*L+a*Y := by
  let J := 2*(x-n*t)*n
  have hj : J≠0 := mul_ne_zero (mul_ne_zero (by decide) hd) hn
  obtain ⟨a,b,he,hb,hb0,ha,hm1,hm2⟩ := CubicGapPell.large_solution hD hs
    (abs_pos.mpr (mul_ne_zero hj hm)) (|J| * H)
  obtain ⟨k,hk,hk'⟩ := sign hb0 ha hD hne
  have hh : J*M∣k := (abs_dvd ..).mp (by rcases hk with e|e <;> simpa [e] using hm2)
  have hk2 : a^2-D*k^2=1 := by rcases hk with e|e <;> simpa [e] using he
  obtain ⟨i,hi⟩ := (abs_dvd ..).mp hm1
  obtain ⟨j,hj'⟩ := hh
  let h := M*(i*L+D*j*Y)
  let u := M*((x-n*t)*n*(j*L+i*Y))
  have eq : J*h=(a-1)*L+D*k*Y := by dsimp [h];rw [hi,hj'];ring
  refine ⟨h,u,a,k,dvd_mul_right _ _,dvd_mul_right _ _,?_,hk2,?_,?_⟩
  · rw [←eq,abs_mul] at hk'
    exact lt_of_mul_lt_mul_left (hb.trans_le hk') (abs_nonneg _)
  · dsimp [J] at eq;linear_combination eq
  · dsimp [u];dsimp [J] at hi hj';linear_combination -Y*hi-L*hj'

theorem pell_step (hp : valid n r s t x y z) (hn : n≠0)
    (hD : 0<disc n t x y z) (hs : ¬IsSquare (disc n t x y z))
    (hne : marker n r s t x≠0 ∨ y-z≠0) (hm : M≠0) (H : ℤ) :
    ∃ h u : ℤ, M∣h ∧ M∣u ∧ H< |h| ∧ valid n r s (t+h) (x+n*h) (y+u) (z-u) := by
  have hd : x-n*t≠0 := by intro e;unfold disc at hD;rw [show n*t-x=0 by omega,mul_zero] at hD;omega
  obtain ⟨h,u,a,b,h1,h2,h3,he,hl,hy⟩ := pell_parameters hn hd hD hs hne hm H
  refine ⟨h,u,h1,h2,h3,(step hp).mpr ?_⟩
  let R := marker n r s t x
  let D := disc n t x y z
  let Y := y-z
  have hx : (R+2*(x-n*t)*n*h)^2-D*(Y+2*u)^2=R^2-D*Y^2 := by
    change R+2*(x-n*t)*n*h=a*R+D*b*Y at hl
    change Y+2*u=b*R+a*Y at hy
    rw [hl,hy]
    change a^2-D*b^2=1 at he
    linear_combination (R^2-D*Y^2)*he
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (4:ℤ)≠0) hd)
  unfold L
  dsimp [R,D,Y,marker,disc] at hx
  linear_combination hx

#print axioms pell_parameters
#print axioms pell_step
end ThreeCubesResearch.IDShift
