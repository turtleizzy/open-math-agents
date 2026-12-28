import Dec28MarkedEight

/-! The parity condition and all the small local conditions on the moving cube base. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid ResidualTransfer CRSplit

variable {n k C D t Y : ℤ} {P M : ℕ} {U : Vec ℤ}

theorem Seed.odd_data (s : Seed n P k C D U) (hn : n%2≠0) :
    D=k^3-n ∧ 2∣C := by
  have d := s.chart.d
  have c := s.chart.c
  simp [scaleTwo,hn] at d c
  refine ⟨by omega,?_⟩
  obtain ⟨w,hw⟩ := s.safe.mark.four (by omega)
  rw [hw] at c
  exact ⟨32*w^4+4*n*w,by linarith only [c]⟩

theorem Seed.avoid_two (s : Seed n P k C D U)
    (h : BaseResidue n P t) (b : D*Y=baseTop n C D t) :
    ¬2∣Y^3-n := by
  by_cases hn : n%2=0
  · have eq : 4*Y ≡ 4 [ZMOD 8] :=
      ((s.even_data hn).2.1.symm.mul_right Y).trans (by rw [b];exact (s.eight hn h).2)
    have e : Y ≡ 1 [ZMOD 2] := by unfold Int.ModEq at *;omega
    have o := e.pow 3
    unfold Int.ModEq at o
    omega
  obtain ⟨d,c⟩ := s.odd_data hn
  have et : 2∣t := by have v:=h.parity;unfold Int.ModEq at v;omega
  have dv : 2∣D*Y := by
    rw [b,baseTop]
    exact dvd_add c (dvd_mul_of_dvd_right
      (dvd_pow (dvd_mul_of_dvd_left et _) (by decide)) _)
  have cp : IsCoprime 2 D := by rw [d];exact s.chart.split.two.symm
  have dy : 2∣Y^3 := dvd_pow (cp.dvd_of_dvd_mul_left dv) (by decide)
  omega

theorem Seed.free_input (s : Seed n P k C D U) (r : Range n P M) (l : Level n)
    (h : BaseResidue n P t) (b : D*Y=baseTop n C D t) :
    FreeInput n Y P := by
  have z := r.seven
  have cross (p : ℕ) (hp : p.Prime) (gt : 2<p) (hl : p≤P) : Cross n k Y p := by
    have dv : (p:ℤ)∣digits p := by
      by_cases e : p=3
      · subst p;decide
      simp [digits,e]
    exact s.cross b (dv.trans (h.vanish p hp gt hl))
  have c : Cross n k Y 27 := s.cross b (h.vanish 3 Nat.prime_three (by decide) (by omega))
  obtain ⟨e,f⟩ := c.ramified s
  refine ⟨l,?_,e,?_,Cross.seven s.safe (cross 7 (by decide) (by decide) z),f⟩
  · intro p hp hl
    have := hp.two_le
    by_cases g : 2<p
    · exact Cross.free s.safe hp g hl (cross p hp g hl)
    have d : p=2 := by omega
    subst p
    exact s.avoid_two h b
  intro p hp gt pb
  have u : p≤P := le_of_not_gt (fun e => r.large e pb)
  exact Cross.level s.safe hp gt pb (cross p hp (by omega) u)

#print axioms Seed.free_input

end ThreeCubesResearch.CubicBalance
