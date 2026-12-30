import Dec30NXSyncFinite

/-! Lifting every unit represented by the Eisenstein norm. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {p : ℕ} [hp : Fact p.Prime] {n : ℤ}

theorem finite_power (i : ¬(p:ℤ)∣3) (u : IsCoprime n (p:ℤ)) (k : ℕ) :
    ∃ X : Eis, X.norm ≡ n [ZMOD (p:ℤ)^k] := by
  obtain ⟨x,y,a⟩ := finite i n
  have t := Nat.prime_iff_prime_int.mp hp.out
  have ne := t.coprime_iff_not_dvd.mp u.symm
  have r (a b : ℤ) : (⟨a,b⟩:Eis).norm = a^2-a*b+b^2 := norm_formula _
  have ds : ¬(p:ℤ)∣(2*x-y) ∨ ¬(p:ℤ)∣(2*y-x) := by
    by_contra! h
    obtain ⟨⟨a1,h1⟩,⟨a2,h2⟩⟩ := h
    have b : (p:ℤ)∣3*(⟨x,y⟩:Eis).norm := by
      rw [r]
      refine ⟨(2*x-y)*a1+(x+y)*a2,?_⟩
      linear_combination (2*x-y)*h1+(x+y)*h2
    rcases t.dvd_or_dvd b with v|v
    · exact i v
    exact ne (a.dvd_iff.mp v)
  rw [r] at a
  have l (a b : ℤ) (h : a^2-a*b+b^2 ≡ n [ZMOD p]) (g : ¬(p:ℤ)∣2*a-b) :
      ∃ X : Eis, X.norm ≡ n [ZMOD (p:ℤ)^k] := by
    obtain ⟨r',e⟩ := h.symm.dvd
    obtain ⟨c,_,w,j⟩ := quad (p:=(p:ℤ)) (a:=1) (b:=-b) (c:=b^2-n) (x:=a)
      ⟨r',by linear_combination e⟩
      (by rw [mul_one,←sub_eq_add_neg]; exact (t.coprime_iff_not_dvd.mpr g).symm) k
    refine ⟨⟨c,b⟩,?_⟩
    rw [r]
    exact (Int.modEq_iff_dvd.mpr ⟨w,by linear_combination j⟩).symm
  rcases ds with g|g
  · exact l x y a g
  exact l y x (by rw [show y^2-y*x+x^2=x^2-x*y+y^2 by ring]; exact a) g

#print axioms finite_power

end Sync

end ThreeCubesResearch.NX
