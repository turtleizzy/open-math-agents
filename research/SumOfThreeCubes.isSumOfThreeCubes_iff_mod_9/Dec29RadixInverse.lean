import Dec29RadixCore

/-! Reading a fixed denominator in a coprime base and moving on an integral line. -/
namespace ThreeCubesResearch.Radix

variable {q : ℕ} {D : ℤ}

theorem residue (hq : 0 < q) (cop : IsCoprime D (q:ℤ)) (j : ℕ) :
    ∃ u : ℤ, 0 ≤ u ∧ u < (q:ℤ)^j ∧ (q:ℤ)^j ∣ D*u-1 := by
  obtain ⟨a,b,h⟩ := (show IsCoprime D ((q:ℤ)^j) from cop.pow_right)
  have hp : 0 < (q:ℤ)^j := pow_pos (by exact_mod_cast hq) _
  refine ⟨a%(q:ℤ)^j,Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp,?_⟩
  exact ⟨-b-D*(a/(q:ℤ)^j),by linear_combination h + D*Int.emod_add_mul_ediv a ((q:ℤ)^j)⟩

theorem inverse (hq : 0 < q) (cop : IsCoprime D (q:ℤ)) :
    ∃ t : Digits q, ∀ j : ℕ, (q:ℤ)^j ∣ D*t.val j-1 := by
  classical
  choose u hu lt res using residue hq cop
  have dv (j : ℕ) : (q:ℤ)^j ∣ u (j+1)-u j := by
    apply ((show IsCoprime ((q:ℤ)^j) D from cop.symm.pow_left).dvd_of_dvd_mul_left)
    rw [show D*(u (j+1)-u j) = (D*u (j+1)-1)-(D*u j-1) by ring]
    exact dvd_sub ((pow_dvd_pow _ (Nat.le_succ _)).trans (res (j+1))) (res j)
  choose v hv using dv
  have bound (j : ℕ) : |v j| ≤ (q:ℤ) := by
    have pos : 0 < (q:ℤ) := by exact_mod_cast hq
    have hp : 0 < (q:ℤ)^j := pow_pos pos _
    have l := lt (j+1)
    rw [pow_succ] at l
    have g := pow_le_pow_right₀ (show (1:ℤ)≤q by omega) (Nat.le_succ j)
    rw [pow_succ] at g
    apply le_of_mul_le_mul_left _ hp
    have e := hv j
    rw [← abs_of_pos hp,←abs_mul,abs_of_pos hp,←e]
    exact abs_le.mpr ⟨by linarith [hu (j+1),lt j],by linarith [hu j]⟩
  exact ⟨⟨u,v,q,bound,fun j => by linear_combination hv j⟩,res⟩

def through (t : Digits q) (U V : ℤ) : Digits q where
  val j := U+t.val j*V
  step j := t.step j*V
  bound := t.bound*|V|
  short j := by rw [abs_mul];exact mul_le_mul_of_nonneg_right (t.short j) (abs_nonneg _)
  next j := by rw [t.next]; ring

theorem through_num (t : Digits q) (D A U : ℤ) (j : ℕ)
    (e : (q:ℤ)^j ∣ D*t.val j-1) :
    (q:ℤ)^j ∣ D*(through t U (A-D*U)).val j-A := by
  change (q:ℤ)^j ∣ D*(U+t.val j*(A-D*U))-A
  rw [show D*(U+t.val j*(A-D*U))-A = (D*t.val j-1)*(A-D*U) by ring]
  exact dvd_mul_of_dvd_left e _

#print axioms residue
#print axioms inverse
#print axioms through_num

end ThreeCubesResearch.Radix
