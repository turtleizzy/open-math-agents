import Dec26GURotateSecant
import CubicGapPell

/-! A primitive infinite family from the rotated secant with g=z. -/
namespace ThreeCubesResearch.GURotateSecant.Pell

def f (q t : ℤ) := q^2+7*q*t-9*t^2
def X (q t : ℤ) := q^4+6*q^3*t-31*q^2*t^2-36*q*t^3-81*t^4
def Y (q t : ℤ) := 2*q^4+21*q^3*t+31*q^2*t^2+36*q*t^3+81*t^4
def Z (q t : ℤ) := -q*(q+9*t)*(2*q^2+2*q*t+9*t^2)
def target (q t : ℤ) := q^5*(q+9*t)

theorem polynomial (q t : ℤ) :
    X q t^3+Y q t^3+Z q t^3=target q t*f q t^3 := by
  unfold X Y Z target f
  ring

theorem combination (q t : ℤ) :
    (q*t-q^2)*X q t+(2*q^2+26*q*t-9*t^2)*Y q t+(q^2+24*q*t)*Z q t=f q t^3 := by
  unfold X Y Z f
  ring

theorem chord {q t : ℤ} (e : f q t= -1) :
    let n := -target q t
    let g := q^2
    let h := 3*t*q^3
    let s := X q t+Y q t
    let l := X q t-Y q t
    g^3=V n g h ∧ W n g h*s=3*g*n*(n+g^3) ∧
    g^2*Z q t=n-B g h*s ∧ 3*g^3*l=Q n g h*s+P n g h := by
  dsimp only
  unfold f at e
  unfold target X Y Z V W B Q P
  refine ⟨by ring,?_,?_,?_⟩
  · linear_combination -27*q^12*t*(q+9*t)*e
  · linear_combination q^5*(q+9*t)*e
  linear_combination 6*q^6*(q^2+11*q*t+9*t^2)*e

theorem family (M H : ℤ) (hm : 0<M) :
    ∃ q t : ℤ, 0<t ∧ t<q ∧ H<t ∧ f q t= -1 ∧
      H<target q t ∧ target q t ≡ 10 [ZMOD M] ∧
      (-X q t)^3+(-Y q t)^3+(-Z q t)^3=target q t ∧
      ∀ c : ℤ, c∣X q t → c∣Y q t → c∣Z q t → c∣1 := by
  have ns : ¬IsSquare (85:ℤ) := by
    rintro ⟨x,h⟩
    have : x≤-10 ∨ -9≤x ∧ x≤9 ∨ 10≤x := by omega
    rcases this with l|⟨l,u⟩|u <;> nlinarith
  obtain ⟨x,y,h,hi,hy,hx,dx,dy⟩ := CubicGapPell.large_solution (D:=85) (by decide) ns hm H
  let q := x+11*y
  let t := x+9*y
  have tp : 0<t := by unfold t;omega
  have tq : t<q := by unfold q t;omega
  have ht : H<t := by unfold t;omega
  have eq : f q t= -1 := by unfold f q t;linear_combination -h
  have gt : t<target q t := by
    have q1 : 1≤q := by omega
    exact lt_of_lt_of_le (show t<q+9*t by omega)
      (le_mul_of_one_le_left (by omega) (one_le_pow₀ q1))
  refine ⟨q,t,tp,tq,ht,eq,ht.trans gt,?_,?_,?_⟩
  · have cq : q ≡ 1 [ZMOD M] := Int.modEq_iff_dvd.mpr (by
      obtain ⟨a,ha⟩ := dx
      obtain ⟨b,hb⟩ := dy
      exact ⟨-a-11*b,by unfold q;linear_combination -ha-11*hb⟩)
    have ct : t ≡ 1 [ZMOD M] := Int.modEq_iff_dvd.mpr (by
      obtain ⟨a,ha⟩ := dx
      obtain ⟨b,hb⟩ := dy
      exact ⟨-a-9*b,by unfold t;linear_combination -ha-9*hb⟩)
    simpa [target] using (cq.pow 5).mul (cq.add (ct.mul_left 9))
  · have e := polynomial q t
    rw [eq] at e
    linear_combination -e
  intro c a b d
  have m := dvd_add (dvd_add (dvd_mul_of_dvd_right a (q*t-q^2))
    (dvd_mul_of_dvd_right b (2*q^2+26*q*t-9*t^2))) (dvd_mul_of_dvd_right d (q^2+24*q*t))
  rw [combination,eq] at m
  simpa using m

#print axioms polynomial
#print axioms combination
#print axioms chord
#print axioms family
end ThreeCubesResearch.GURotateSecant.Pell
