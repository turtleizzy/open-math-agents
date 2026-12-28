import Dec27GEQuintic
import Mathlib.RingTheory.Coprime.Basic

/-! Weighted trace and a quartic sufficient condition for the zero weight. -/

namespace ThreeCubesResearch.Dec27GE.Weighted

theorem trace (x y z r : ℤ) :
    4*((r^3+2)^2*(x^3+y^3+z^3)-(r^2*x+y+z)^3)=
      (4*(r^3+1)*x+r*(r^3+4)*(y+z))*(2*x-r*(y+z))^2+
      3*(r^3+2)^2*(y+z)*(y-z)^2 := by ring

theorem zero_level (n t y z : ℤ) :
    (-3*n*t^2)^3+y^3+z^3=n ↔ y^3+z^3=n*(1+27*n^2*t^6) := by
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

theorem quartic {n t u v M : ℤ} (e : M=n^2*u^2+3*v^2)
    (h : M^2=16*u+144*t^3*v) :
    M*(16-n^2*u*M)=48*v*(v-3*n^2*t^3*u) := by
  linear_combination 16*e-n^2*u*h

theorem denominator {n t u v M : ℤ} (e : M=n^2*u^2+3*v^2)
    (h : M^2=16*u+144*t^3*v) (cp : IsCoprime M (3*v)) :
    M ∣ 4*(v-3*n^2*t^3*u) := by
  obtain ⟨k,hk⟩ : (4:ℤ)∣M := by
    rw [mul_assoc 144] at h
    have p : (2:ℤ)∣M := Int.prime_two.dvd_of_dvd_pow (n:=2) (by omega)
    obtain ⟨b,hb⟩ := p
    have p' : (2:ℤ)∣b := Int.prime_two.dvd_of_dvd_pow (n:=2) (by
      rw [hb,show (2*b)^2=4*b^2 by ring] at h
      omega)
    omega
  apply cp.dvd_of_dvd_mul_left
  refine ⟨4-n^2*u*k,?_⟩
  have id := quartic e h
  rw [hk] at id ⊢
  linarith

theorem level {n t u v M p d : ℤ} (e : M=n^2*u^2+3*v^2)
    (h : M^2=16*u+144*t^3*v) (hn : M≠0)
    (hp : 4*p=n*M) (hd : M*d=4*(v-3*n^2*t^3*u)) :
    p^3+3*p*d^2=4*n*(1+27*n^2*t^6) := by
  have norm : n^2*(u+9*t^3*v)^2+3*(v-3*n^2*t^3*u)^2=M*(1+27*n^2*t^6) := by
    linear_combination -(1+27*n^2*t^6)*e
  have id : 64*M*(p^3+3*p*d^2-4*n*(1+27*n^2*t^6))=0 := by
    calc
      _ = M*(4*p)^3+48*(4*p)*M*d^2-256*n*M*(1+27*n^2*t^6) := by ring
      _ = n^3*(M^2)^2+48*n*(M*d)^2-256*n*M*(1+27*n^2*t^6) := by rw [hp];ring
      _ = 0 := by rw [h,hd];linear_combination 256*n*norm
  exact sub_eq_zero.mp ((mul_eq_zero.mp id).resolve_left (mul_ne_zero (by norm_num) hn))

theorem lift {n t u v M : ℤ} (e : M=n^2*u^2+3*v^2)
    (h : M^2=16*u+144*t^3*v) (hn : M≠0) (cp : IsCoprime M (3*v))
    (hp : M%8=4) (odd : n%2=1) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  obtain ⟨d,hd⟩ := denominator e h cp
  obtain ⟨k,hk⟩ : (4:ℤ)∣M := by omega
  let p := n*k
  have le := level (p:=p) e h hn (by unfold p;rw [hk];ring) hd.symm
  have po : ¬(2:ℤ)∣p := by
    unfold p
    intro h2
    rcases Int.prime_two.dvd_or_dvd h2 with h2|h2 <;> omega
  have dp : ¬(2:ℤ)∣d := by
    intro he
    obtain ⟨b,hb⟩ := he
    rw [hb,show 3*p*(2*b)^2=12*(p*b^2) by ring,mul_assoc 4] at le
    exact po (Int.prime_two.dvd_of_dvd_pow (n:=3) (by omega))
  obtain ⟨y,hy⟩ : (2:ℤ)∣p+d := by omega
  obtain ⟨z,hz⟩ : (2:ℤ)∣p-d := by omega
  refine ⟨-3*n*t^2,y,z,(zero_level n t y z).mpr ?_⟩
  rw [show p=y+z by omega,show d=y-z by omega] at le
  linarith

#print axioms trace
#print axioms lift

end ThreeCubesResearch.Dec27GE.Weighted
