import PackedPrimeData
import WindowRows

/-! Certification of the stated residue-class tables against all prime
logarithm tags in their corresponding inclusive intervals. -/
namespace GoldbachFinite
open Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

private def numericalRow (P d : ℕ) : ℕ :=
  (packed51000 % radix^(P+1)) % (radix^d-1)

private theorem endpoint_50000 :
    ∀ d ∈ windowModuli, numericalRow 50000 d = rowCode 50000 d := by decide +kernel
private theorem endpoint_50500 :
    ∀ d ∈ windowModuli, numericalRow 50500 d = rowCode 50500 d := by decide +kernel
private theorem endpoint_50998 :
    ∀ d ∈ windowModuli, numericalRow 50998 d = rowCode 50998 d := by decide +kernel

theorem certified_window_rows (P : ℕ) (hP : P∈windowEnds) (d : ℕ) (hd : d∈windowModuli)
    (a : ℕ) (ha : a<d) :
    histSum P d a = (rowCode P d % radix^(a+1))/radix^a := by
  have hdpos : 0<d := (by decide : ∀ d ∈ windowModuli, 0<d) d hd
  have hpend : P≤51000 := (by decide : ∀ P ∈ windowEnds, P≤51000) P hP
  have hr : numericalRow P d = rowCode P d := by
    simp only [windowEnds,mem_insert,mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    · exact endpoint_50000 d hd
    · exact endpoint_50500 d hd
    · exact endpoint_50998 d hd
  rw [← hr]
  have h := pack_bucket (by decide : 51000≤1000000) hpend hdpos ha packed51000_ok
  change histSum P d a = getBucket radix (packed51000 % radix^(P+1)) d a
  rw [h]
  unfold histSum
  apply sum_congr rfl
  intro p hp
  have hpP := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
  simp only [primeDigit,primeTag,prime_test_spec (hpP.trans hpend)]

#print axioms GoldbachFinite.certified_window_rows
end GoldbachFinite
