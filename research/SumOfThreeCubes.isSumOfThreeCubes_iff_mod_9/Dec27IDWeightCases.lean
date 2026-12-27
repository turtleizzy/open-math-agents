import Mathlib

/-! Two elementary integral divisor tests for the absolute norm. -/
namespace ThreeCubesResearch.IDWeight

private def signed (i j : ℕ) (s : Bool) : ℤ :=
  if s then ↑(5^i*17^j:ℕ) else -↑(5^i*17^j:ℕ)

private theorem divisors {d : ℤ} {k : ℕ} (h : d ∣ 85^k) :
    ∃ (i j : Fin (k+1)) (s : Bool), d=signed i.val j.val s := by
  have hd : d.natAbs ∣ 5^k*17^k := by
    rw [← mul_pow,show (5:ℕ)*17=85 by decide]
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h
  obtain ⟨x,y,hx,hy,e⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hx
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 17)).mp hy
  refine ⟨⟨i,by omega⟩,⟨j,by omega⟩,?_⟩
  rcases Int.natAbs_eq_iff.mp e with e|e
  · exact ⟨true,e⟩
  · exact ⟨false,e⟩

private theorem squares : ∀ (i j : Fin 3) (s : Bool),
    let d := signed i.val j.val s
    IsSquare (2325*d^2+2244*(7225/d)) → d=17 ∨ d= -25 := by
  intro i j s
  fin_cases i <;> fin_cases j <;> cases s <;> norm_num [signed]

theorem first_case {a d : ℤ} (h : d*(561*a^2+9*a*d-d^2)=7225) : a=1 := by
  have hd : d≠0 := by intro e; norm_num [e] at h
  obtain ⟨i,j,s,e⟩ := divisors (d:=d) (k:=2) ⟨_,h.symm⟩
  have hs : IsSquare (2325*d^2+2244*(7225/d)) := by
    rw [Int.ediv_eq_of_eq_mul_right hd h.symm,
      show 2325*d^2+2244*(561*a^2+9*a*d-d^2)=(1122*a+9*d)^2 by ring]
    exact IsSquare.sq _
  rw [e] at hs
  have ht : d=17 ∨ d= -25 := by rw [e]; exact squares i j s hs
  rcases ht with rfl|rfl
  · have eq : (a-1)*(561*a+714)=0 := by
      apply mul_left_cancel₀ (by decide : (17:ℤ)≠0)
      linear_combination h
    rcases mul_eq_zero.mp eq with eq|eq <;> omega
  · have eq : (a-1)*(561*a+336)=0 := by
      apply mul_left_cancel₀ (by decide : (-25:ℤ)≠0)
      linear_combination h
    rcases mul_eq_zero.mp eq with eq|eq <;> omega

#print axioms first_case

end ThreeCubesResearch.IDWeight
