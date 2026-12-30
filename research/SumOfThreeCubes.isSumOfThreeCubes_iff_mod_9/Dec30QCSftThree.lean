import Dec30QCSftAway

/-! Scale a single primitive value and control the first two digits at three. -/
namespace ThreeCubesResearch.QC

namespace Sft

open CubicPath PrimeDenominatorForms CubicValueCRT

variable {n b k m t s : ℤ} {p : ℕ}

theorem by_nine {a : ℤ} (v : n=a*m) (u : ¬3 ∣ m) (d : a*9 ∣ n-G k t s)
    (e : ℕ) : Represents (C k) n (3^e) := by
  obtain ⟨w,h⟩ := d
  have f : G k t s=a*(m-9*w) := by linear_combination v-h
  have cp : IsCoprime (3:ℤ) m := Int.prime_three.coprime_iff_not_dvd.mpr u
  have z : 9 ∣ m-(m-9*w) := ⟨w,by ring⟩
  obtain ⟨r,_,g⟩ := CubicResidueLifts.at_three
    (transfer_coprime cp ((show (3:ℤ) ∣ 9 by decide).trans z)) z e
  refine ⟨r*t,r*s,?_⟩
  rw [val,scaleG,f,v,Nat.cast_pow,Nat.cast_ofNat,
    show a*m-a*(m-9*w)*r^3=a*(m-(m-9*w)*r^3) by ring]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : e≤e+2)).trans g) _

theorem adjust {a l : ℤ} (d : a ∣ k-l) (v : 3*a ∣ n-G l t s) :
    3*a ∣ n-G k t s := by
  obtain ⟨w,h⟩ := d
  obtain ⟨b,f⟩ := v
  refine ⟨b-w*t*s*((k+l-2)*t+3*s),?_⟩
  unfold G at *
  linear_combination f-3*t*s*((k+l-2)*t+3*s)*h

theorem Rule.first (c : Rule n b k) (hn : n%9=2) : 3 ∣ k-1 := by
  have hv : 3 ∣ b+1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    rw [c.three]
    decide
  obtain ⟨v,f⟩ := hv
  have h : b^3+1=9*(3*v^3-3*v^2+v) := by rw [show b=3*v-1 by omega]; ring
  have e : 9 ∣ 3*k-3 := by
    let w := n/9
    have hw : n=9*w+2 := by unfold w; omega
    refine ⟨n^3*(3*v^3-3*v^2+v)-1-11*w-54*w^2-81*w^3,?_⟩
    rw [c.eq]
    linear_combination n^3*h+(1-n^2-n*(9*w+2)-(9*w+2)^2)*hw
  omega

theorem Rule.unit3 (c : Rule n b k) (hn : n%9=1 ∨ n%9=2) (e : ℕ) :
    Represents (C k) n (3^e) := by
  rcases hn with hn|hn
  · apply by_nine (t:=1) (s:=0) (a:=1) (m:=n) (by ring) (by omega)
    rw [axis]
    omega
  apply by_nine (t:=1) (s:=-1) (a:=1) (m:=n) (by ring) (by omega)
  apply adjust (a:=3) (c.first hn)
  rw [show G (1:ℤ) 1 (-1)=20 by decide]
  omega

#print axioms by_nine
#print axioms Rule.first
#print axioms Rule.unit3

end Sft

end ThreeCubesResearch.QC
