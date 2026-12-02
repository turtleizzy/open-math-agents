module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ThreeCubesResearch.RamifiedVertical

/-- A four-cube representation whose indicated pairs have an indefinite, nonsquare discriminant. -/
public structure Seed (D : ℤ) where
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ
  value : a^3+b^3+c^3+e^3=D
  pos : 0<a+b
  neg : c+e<0
  nonsquare : ¬IsSquare (-(a+b)*(c+e))

public def Seed.negate {D : ℤ} (v : Seed D) : Seed (-D) where
  a := -v.c
  b := -v.e
  c := -v.a
  e := -v.b
  value := by linear_combination -v.value
  pos := by linarith [v.neg]
  neg := by linarith [v.pos]
  nonsquare := by convert v.nonsquare using 2; ring

private theorem gap {B D : ℤ} (b : 0≤B) (lo : B^2<D) (hi : D<(B+1)^2) : ¬IsSquare D := by
  rintro ⟨r,hr⟩
  have he : |r|^2=D := by rw [sq_abs,hr]; ring
  have ar := abs_nonneg r
  by_cases h : |r|≤B
  · nlinarith only [he,lo,mul_nonneg (by omega : 0≤B-|r|) (by omega : 0≤B+|r|)]
  · nlinarith only [he,hi,mul_nonneg (by omega : 0≤|r|-(B+1)) (by omega : 0≤|r|+(B+1))]

/-- Mordell's four linear forms, regrouped for a nonsquare Pell discriminant. -/
public def oddSeed (t : ℤ) (ht : t<0) : Seed (6*t+3) where
  a := 4-t
  b := 4-2*t
  c := t
  e := 2*t-5
  value := by ring
  pos := by omega
  neg := by omega
  nonsquare := by apply gap (B:=6-3*t) <;> nlinarith

/-- A four-cube seed of nonzero total sum for every positive multiple of six. -/
public def evenSeed (D : ℤ) (hd : 0<D) (h6 : 6∣D) : Seed D := by
  let m := 4*D+13
  have m0 : 17≤m := by dsimp [m]; omega
  have m24 : m≡13 [ZMOD 24] := by obtain ⟨i,rfl⟩:=h6; change (4*(6*i)+13)%24=13; omega
  have m5 : m^5%24=13 := Eq.trans (m24.pow 5 : m^5%24=13^5%24) (by decide)
  let t := (m^5-1)/12
  have t2 : t%2=1 := by dsimp [t]; omega
  have mt : 12*t=m^5-1 := by dsimp [t]; omega
  let r := m*t+2
  have m2 : m%2=1 := by change m%24=13 at m24; omega
  have ms2 : m^2%2=1 := Eq.trans (Int.ModEq.pow 2 (show m≡1 [ZMOD 2] from m2) : m^2%2=1^2%2) (by decide)
  have r2 : r%2=1 := by dsimp [r]; rw [Int.add_emod,Int.mul_emod,m2,t2]; decide
  let A := (m^2+t)/2
  let B := (m^2-t)/2
  let C := (r-1)/2
  let E := (-r-1)/2
  have aeq : 2*A=m^2+t := by dsimp [A]; omega
  have beq : 2*B=m^2-t := by dsimp [B]; omega
  have ceq : 2*C=r-1 := by dsimp [C]; omega
  have eeq : 2*E= -r-1 := by dsimp [E]; omega
  have repl : A^3+B^3+C^3+E^3=D := by
    have eq : 8*(A^3+B^3+C^3+E^3)=(m^2+t)^3+(m^2-t)^3+(r-1)^3+(-r-1)^3 := by
      calc
        _=(2*A)^3+(2*B)^3+(2*C)^3+(2*E)^3 := by ring
        _=_ := by rw [aeq,beq,ceq,eeq]
    have mm : m=4*D+13 := rfl
    dsimp [r] at eq
    have e : 8*(A^3+B^3+C^3+E^3-D)=0 := by linear_combination eq-2*m*mt+2*mm
    omega
  let k := (m^2-1)/2
  let s := (t+r)/2
  have kv : 2*k=m^2-1 := by dsimp [k]; omega
  have sv : 2*s=t+r := by dsimp [s]; omega
  have kl : 1≤k := by nlinarith
  have mu : 0<m^3*(m^2-12) := by exact mul_pos (by positivity) (by nlinarith)
  have tl : m^3≤t := by nlinarith only [mt,mu]
  have kk : k^2<2*s-1 := by
    have ksq := congrArg (·^2) kv
    dsimp [r] at sv
    nlinarith only [ksq,sv,mul_nonneg (show 0≤m+1 by omega) (show 0≤t-m^3 by omega),
      show 0≤m^4 by positivity, show 0≤m^3 by positivity, sq_nonneg m]
  have sk : k<s := by nlinarith [sq_nonneg (k-1)]
  have lh : A+C=k+s := by omega
  have rh : B+E=k-s := by omega
  refine ⟨A,C,B,E,by linarith [repl],by omega,by omega,?_⟩
  rw [lh,rh]
  apply gap (B:=s-1) (by omega)
  · nlinarith only [kk]
  · nlinarith [sq_pos_of_pos (show 0<k by omega)]

/-- Both signs and parities are covered for every nonzero multiple of three. -/
public theorem hasSeed (D : ℤ) (nz : D≠0) (hd : 3∣D) : Nonempty (Seed D) := by
  by_cases e : 6∣D
  · by_cases h : 0<D
    · exact ⟨evenSeed D h e⟩
    · exact ⟨by simpa using (evenSeed (-D) (by omega) (by simpa using e)).negate⟩
  · by_cases h : D<0
    · have eq : 6*((D-3)/6)+3=D := by omega
      exact ⟨by simpa only [eq] using oddSeed ((D-3)/6) (by omega)⟩
    · have eq : -(6*((-D-3)/6)+3)=D := by omega
      exact ⟨by simpa only [eq] using (oddSeed ((-D-3)/6) (by omega)).negate⟩

#print axioms hasSeed
end ThreeCubesResearch.RamifiedVertical
