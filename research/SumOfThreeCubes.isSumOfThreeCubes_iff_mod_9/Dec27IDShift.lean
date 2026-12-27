import Mathlib
import Dec26GridCubic

/-! A quadratic step on the auxiliary norm surface, and its local invariant. -/
namespace ThreeCubesResearch.IDShift
open NormGrid

def valid (n r s t x y z : ℤ) :=
  x^3+y^3+z^3=n*N n ⟨r,s,t⟩

def L (n r s t h x : ℤ) := (x-n*t)*(x+n*t+n*h)+n*r*s

variable {n r s t h x y z u : ℤ}

theorem step (hp : valid n r s t x y z) :
    valid n r s (t+h) (x+n*h) (y+u) (z-u) ↔
      (y+z)*u*(y-z+u)= -n*h*L n r s t h x := by
  simp only [valid,N] at hp ⊢
  unfold L
  constructor
  · intro hh
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination hh-hp
  · intro he
    linear_combination hp+3*he

private theorem cubic (a : ℤ) : a^3%9=0 ∨ a^3%9=1 ∨ a^3%9=8 := by
  have hc : a ≡ a%9 [ZMOD 9] := by simp [Int.ModEq]
  rw [show a^3%9=(a%9)^3%9 from hc.pow 3]
  have h := Int.emod_nonneg a (by decide : (9:ℤ)≠0)
  have h' := Int.emod_lt_of_pos a (by decide : (0:ℤ)<9)
  interval_cases a%9 <;> decide

private theorem three (a : ℤ) : a^3%3=a%3 := by
  have hc : a ≡ a%3 [ZMOD 3] := by simp [Int.ModEq]
  rw [show a^3%3=(a%3)^3%3 from hc.pow 3]
  have h := Int.emod_nonneg a (by decide : (3:ℤ)≠0)
  have h' := Int.emod_lt_of_pos a (by decide : (0:ℤ)<3)
  interval_cases a%3 <;> decide

def hard (n : ℤ) := n%9=3 ∨ n%9=6

private theorem hard_residue {a b c : ℤ} (h : hard (a+b+c))
    (h1 : a%9=0 ∨ a%9=1 ∨ a%9=8) (h2 : b%9=0 ∨ b%9=1 ∨ b%9=8)
    (h3 : c%9=0 ∨ c%9=1 ∨ c%9=8) : a%3≠0 ∧ b%3≠0 ∧ b%3=c%3 := by
  unfold hard at h
  rcases h1 with h1|h1|h1 <;> omega

theorem same (hn : hard n) (hm : N n ⟨r,s,t⟩%9=1) (hp : valid n r s t x y z) :
    ¬3∣x ∧ ¬3∣y+z ∧ 3∣y-z := by
  unfold valid at hp
  have eq : (x^3+y^3+z^3)%9=n%9 := by rw [hp,Int.mul_emod,hm,mul_one,Int.emod_emod]
  have hc := hard_residue (a:=x^3) (b:=y^3) (c:=z^3)
    (by unfold hard; rw [eq]; exact hn) (cubic x) (cubic y) (cubic z)
  have t1 := three x
  have t2 := three y
  have t3 := three z
  unfold hard at hn
  omega

theorem coeff (hn : hard n) (hm : N n ⟨r,s,t⟩%9=1) : 3∣s := by
  have eq : (r^3+n*s^3)%9=1 := by
    obtain ⟨k,hk⟩ : 3∣n := by unfold hard at hn;omega
    have hc : r^3+n*s^3 ≡ N n ⟨r,s,t⟩ [ZMOD 9] :=
      Int.modEq_iff_dvd.mpr ⟨k^2*t^3-k*r*s*t,by simp only [N,hk];ring⟩
    exact Eq.trans hc hm
  rw [Int.add_emod,Int.mul_emod] at eq
  have c1 := cubic r
  have c2 := cubic s
  have t2 := three s
  unfold hard at hn
  rcases hn with e|e <;> rw [e] at eq <;> omega

theorem step_three (hn : hard n) (hm : N n ⟨r,s,t⟩%9=1) (hp : valid n r s t x y z)
    (hq : valid n r s (t+h) (x+n*h) (y+u) (z-u)) : 3∣h ∧ 3∣u := by
  obtain ⟨hx,hs,hy⟩ := same hn hm hp
  have he := (step hp).mp hq
  have hn3 : 3∣n := by unfold hard at hn; omega
  have hl : ¬3∣L n r s t h x := by
    intro hl
    have hc : 3∣n*(h*x-n*t^2-n*t*h+r*s) := dvd_mul_of_dvd_left hn3 _
    apply hx
    apply Int.prime_three.dvd_of_dvd_pow (n:=2)
    rw [show x^2=L n r s t h x-n*(h*x-n*t^2-n*t*h+r*s) by unfold L;ring]
    exact dvd_sub hl hc
  have hu : 3∣u := by
    have h0 : 3∣(y+z)*u*(y-z+u) := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_neg.mpr hn3) h) _
    rcases Int.prime_three.dvd_mul.mp h0 with d|d
    · exact (Int.prime_three.dvd_mul.mp d).resolve_left hs
    · simpa using dvd_sub d hy
  have h9 : 9∣n*h*L n r s t h x := by
    rw [show n*h*L n r s t h x= -((y+z)*u*(y-z+u)) by linear_combination he]
    exact dvd_neg.mpr (mul_dvd_mul (dvd_mul_of_dvd_right hu _) (dvd_add hy hu))
  obtain ⟨k,hk⟩ := hn3
  have hk' : ¬3∣k := by unfold hard at hn; omega
  have h3 : 3∣k*h*L n r s t h x := by
    obtain ⟨l,hl⟩ := h9
    refine ⟨l,?_⟩
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination hl - h*L n r s t h x*hk
  exact ⟨(Int.prime_three.dvd_mul.mp ((Int.prime_three.dvd_mul.mp h3).resolve_right hl)).resolve_left hk',hu⟩

theorem invariant (hn : hard n) (hm : N n ⟨r,s,t⟩%9=1) (hp : valid n r s t x y z)
    (hq : valid n r s (t+h) (x+n*h) (y+u) (z-u)) :
    81∣N n ⟨r,s,t+h⟩-N n ⟨r,s,t⟩ := by
  obtain ⟨k,hk⟩ : 3∣n := by unfold hard at hn;omega
  obtain ⟨i,hi⟩ := coeff hn hm
  obtain ⟨j,hj⟩ := (step_three hn hm hp hq).1
  refine ⟨k^2*(t^2*j+3*t*j^2+3*j^3)-k*r*i*j,?_⟩
  simp only [N,hk,hi,hj]
  ring

#print axioms step
#print axioms step_three
#print axioms invariant

end ThreeCubesResearch.IDShift
