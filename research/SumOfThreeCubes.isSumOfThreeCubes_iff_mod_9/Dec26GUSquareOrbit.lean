import Dec26GUSquarePell

/-! Nontrivial Pell solutions on both sides of level zero with
s(4n−s³)<0. They share their pair sum, which is unbounded. -/
namespace ThreeCubesResearch.GUSquare.Pell

variable {s p u A m U V : ℤ}

theorem move (h : Pell s p u A m) (unit : U^2-3*A*p^3*V^2=1)
    (hu : 4*u^2∣U-1) (hv : 4*u^2∣V) :
    Pell (U*s+3*m*V) p u A (U*m+A*p^3*s*V) := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  refine ⟨h.nz,?_,?_,?_⟩
  · obtain ⟨x,y,e⟩ := h.cop
    exact ⟨x,y-6*x*u*p*(i*s+3*m*j),by
      linear_combination e+3*x*p*s*hi+9*x*p*m*hj⟩
  · linear_combination h.norm+(3*m^2-A*p^3*s^2)*unit
  obtain ⟨r,hr⟩ := h.res
  exact ⟨r+i*(3*s*p^2+3*m)+j*(9*m*p^2+3*A*p^3*s),by
    linear_combination hr+(3*s*p^2+3*m)*hi+(9*m*p^2+3*A*p^3*s)*hj⟩

def base (s m : ℤ) := -54*m^3+15*m^2*s+54*m^2+30*m*s-18*m+10*s+10

def achieved (s n : ℤ) : Prop :=
  ∃ x y z : ℤ, x+y=s ∧ n=x^3+y^3+z^3 ∧ IsCoprime (s^3-4*n) (2*z)

theorem small (h : s^2=3*m^2+1) (hs : s%4=3) (hm : m%4=0) :
    ∃ n : ℤ, achieved s n ∧ 64*n=base s m := by
  have co : IsCoprime (3*s*1) (2*1) := by
    rw [mul_one,mul_one]
    exact (Int.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have g : Pell s 1 1 1 m := by
    refine ⟨one_ne_zero,co,by linear_combination -h,?_⟩
    norm_num
    omega
  obtain ⟨n,v,_,hl,hh⟩ := g.produce
  refine ⟨n,hh,?_⟩
  unfold base
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination hl-4*(9*m-16*s-9)*h

theorem grow (H : ℕ) : ∃ s m : ℤ, s^2=3*m^2+1 ∧ s%4=3 ∧ m%4=0 ∧
    H+200≤ m ∧ H+200≤ s := by
  induction H with
  | zero => exact ⟨1351,780,by decide,by decide,by decide,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨s,m,h,hs,hm,em,es⟩ := ih
    refine ⟨97*s+168*m,56*s+97*m,by linear_combination h,?_,?_,?_,?_⟩ <;> omega

theorem bounds (h : s^2=3*m^2+1) (hs : 200≤ s) (hm : 200≤ m) :
    -6*s^3<base s m ∧ base s m< -5*s^3 ∧
    15*s^3<base s (-m) ∧ base s (-m)<16*s^3 := by
  have lm : 17*m≤10*s := by nlinarith
  have um : 4*s≤7*m := by nlinarith
  have vm := mul_le_mul_of_nonneg_right um (show 0≤ m by omega)
  have wm := mul_le_mul_of_nonneg_right um (sq_nonneg m)
  have xm := mul_le_mul_of_nonneg_right lm (sq_nonneg m)
  have cm := mul_le_mul_of_nonneg_right hm (sq_nonneg m)
  have dm := mul_le_mul_of_nonneg_right hm (show 0≤ m by omega)
  have pm := mul_nonneg (show 0≤ m by omega) (show 0≤ s by omega)
  have eq : s^3=3*m^2*s+s := by linear_combination s*h
  unfold base
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem both (H : ℕ) : ∃ s n k : ℤ, H<s ∧ achieved s n ∧ achieved s k ∧
    -6*s^3<64*n ∧ 64*n< -5*s^3 ∧ 15*s^3<64*k ∧ 64*k<16*s^3 := by
  obtain ⟨s,m,h,hs,hm,em,es⟩ := grow H
  obtain ⟨n,hn,en⟩ := small h hs hm
  obtain ⟨k,hk,ek⟩ := small (m:= -m) (by simpa using h) hs (by omega)
  exact ⟨s,n,k,by omega,hn,hk,by rw [en,ek]; exact bounds h (by omega) (by omega)⟩

#print axioms move
#print axioms both
end ThreeCubesResearch.GUSquare.Pell
