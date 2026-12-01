import WindowBranch
import WindowArithmetic

/-! Uniform reflection for the complete finite-window arithmetic table. -/

namespace GoldbachFinite
open Finset

structure FullWindow where
  L : ℕ
  U : ℕ
  B : ℕ
  moduli : Finset ℕ
  caps : Array (Array ℕ)

def FullWindow.cap (w : FullWindow) (d a : ℕ) : ℕ :=
  ((w.caps[d]?).getD #[])[a]?.getD 0

def packedDigit (v a : ℕ) : ℕ := (v >>> (52*a)) % radix

theorem packedDigit_eq (v a : ℕ) : packedDigit v a = (v % radix^(a+1))/radix^a := by
  rw [packedDigit,pow_succ,Nat.mod_mul_right_div_self,Nat.shiftRight_eq_div_pow]
  simp [radix,pow_mul]

def FullWindow.rowTest (w : FullWindow) (code : ℕ → ℕ → ℕ) (d a : ℕ) : Bool :=
  if a.Coprime d then
    let c := w.cap d (a % (d.gcd w.B))
    let lo := packedDigit (code (w.L-2) d) a
    let hi := packedDigit (code (w.U-2) d) a
    decide (w.U*scale + d.totient*logHi w.U ≤ d.totient*(6931*(lo/packBase)+c) ∧
      d.totient*(6932*(hi/packBase+hi%packBase)) ≤ w.L*scale+d.totient*c)
  else true

def FullWindow.numCases (w : FullWindow) : ℕ :=
  if w.B=0 then (w.U-w.L)/2+1 else w.B

def FullWindow.representative (w : FullWindow) (i : ℕ) : ℕ :=
  if w.B=0 then w.L+2*i else i

def FullWindow.budgetTest (w : FullWindow) (i : ℕ) : Bool :=
  decide (5*(∑ d ∈ w.moduli, logHi d * w.cap d ((w.representative i) % (d.gcd w.B))) ≤ w.L*scale^2)

/-- The numerical data in a window are accepted only after checking its modulus
coverage, both endpoint inequalities, and the integer budgets of all cases. -/
theorem fullWindow_of_checks (w : FullWindow) (code : ℕ→ℕ→ℕ)
    (h4 : 4≤w.L) (hU : w.U≤1000000) (hpar : Even w.L)
    (hmod : branchModuli w.L w.U ⊆ w.moduli)
    (hlo : ∀ d ∈ w.moduli, ∀ a < d, histSum (w.L-2) d a = (code (w.L-2) d % radix^(a+1))/radix^a)
    (hhi : ∀ d ∈ w.moduli, ∀ a < d, histSum (w.U-2) d a = (code (w.U-2) d % radix^(a+1))/radix^a)
    (hrow : ∀ d ∈ w.moduli, onRange (w.rowTest code d) 0 d)
    (hbudget : ∀ i<w.numCases, w.budgetTest i)
    {n : ℕ} (hL : w.L ≤ n) (hN : n ≤ w.U) (he : Even n) : filteredWeight n ≤ (1/5:ℝ)*n := by
  have hsub := (active_subset_branchModuli h4 hL hN he).trans hmod
  apply finite_window_certify (h4.trans hL) he hL hN hU (fun d _ => w.cap d (n%(d.gcd w.B)))
  · intro d hd
    have hdM := hsub hd
    obtain ⟨_, hc, hd2, _⟩ := mem_filter.mp hd
    have hcop : (n%d).Coprime d := by rwa [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
    have ha := Nat.mod_lt n (show 0<d by omega)
    have h := onRange_of_mem (hrow d hdM) (Nat.zero_le (n%d)) (by omega)
    rw [FullWindow.rowTest, if_pos hcop] at h
    simpa only [packedDigit_eq,decide_eq_true_eq,
      Nat.mod_mod_of_dvd n (Nat.gcd_dvd_left d w.B),hlo d hdM _ ha,hhi d hdM _ ha] using h
  · obtain ⟨i,hi,hrep⟩ : ∃ i<w.numCases, ∀ d : ℕ, (w.representative i)%(d.gcd w.B)=n%(d.gcd w.B) := by
      by_cases hB : w.B=0
      · obtain ⟨v,hv⟩ := he
        obtain ⟨k,hk⟩ := hpar
        refine ⟨(n-w.L)/2, ?_, ?_⟩
        · simp only [FullWindow.numCases,hB,if_true]; omega
        · intro d
          simp only [FullWindow.representative,hB,if_true]
          rw [show w.L+2*((n-w.L)/2)=n by omega]
      · refine ⟨n%w.B, by simpa [FullWindow.numCases,hB] using Nat.mod_lt n (Nat.pos_of_ne_zero hB), ?_⟩
        intro d
        simp [FullWindow.representative,hB,Nat.mod_mod_of_dvd n (Nat.gcd_dvd_right d w.B)]
    have hh := of_decide_eq_true (hbudget _ hi)
    simp only [hrep] at hh
    exact (Nat.mul_le_mul_left _ (sum_le_sum_of_subset hsub)).trans (hh.trans (Nat.mul_le_mul_right _ hL))

end GoldbachFinite

#print axioms GoldbachFinite.fullWindow_of_checks
