import Dec30QCSftThree

/-! Three valuation cases at the wild prime. -/
namespace ThreeCubesResearch.QC

namespace Sft

open CubicPath PrimeDenominatorForms CubicValueCRT

variable {n b k m t s : ℤ} {p : ℕ}

theorem Rule.single (c : Rule n b k) (hn : n%9=3) (e : ℕ) :
    Represents (C k) n (3^e) := by
  let w:=n/9
  have v : n=3*(3*w+1) := by unfold w; omega
  have d : 9 ∣ k-(3*w+1) := by
    refine ⟨(3*w+1)^3*b^3,?_⟩
    have q := c.eq
    rw [v] at q
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    linear_combination q
  apply by_nine (t:=3*w+2) (s:=-1) v (by omega)
  apply adjust d
  rw [v]
  exact ⟨(w+1)*(9*w^3+2*w^2-5*w-2),by unfold G; ring⟩

theorem Rule.double (c : Rule n b k) (hn : n%27=18) (e : ℕ) :
    Represents (C k) n (3^e) := by
  let w:=n/27
  have v : n=9*(3*w+2) := by unfold w; omega
  have d : 27 ∣ k-3*(3*w+2) := by
    refine ⟨9*(3*w+2)^3*b^3,?_⟩
    have q := c.eq
    rw [v] at q
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    linear_combination q
  apply by_nine (t:=4) (s:=1) v (by omega)
  apply adjust d
  rw [v]
  exact ⟨-(48*w^2+57*w+17),by unfold G; ring⟩

theorem Rule.triple (c : Rule n b k) (hn : 27 ∣ n) (e : ℕ) :
    Represents (C k) n (3^e) := by
  have dk : 9 ∣ k := by
    have h : 27 ∣ 3*k := by rw [c.eq]; exact dvd_mul_of_dvd_left hn _
    omega
  have v := co_dvd (b:=b) (show 9 ∣ n by omega) dk
  obtain ⟨w,_,t⟩ := CubicResidueLifts.at_three
    (transfer_coprime isCoprime_one_right ((show (3:ℤ) ∣ 9 by decide).trans v)) v e
  refine ⟨w*1,w*1,?_⟩
  rw [val,scaleG,c.diagonal,Nat.cast_pow,Nat.cast_ofNat]
  rw [show n-n*co n b k*w^3=n*(1-co n b k*w^3) by ring]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : e≤e+2)).trans t) _

#print axioms Rule.single
#print axioms Rule.double
#print axioms Rule.triple

end Sft

end ThreeCubesResearch.QC
