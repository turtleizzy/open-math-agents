import Dec30QCLineSample
import Dec30QCLinePrime

/-! Finite witness tables at the six exceptional primes. Each entry encodes 10t + m. -/
namespace ThreeCubesResearch.QC

namespace Line

def modulus (p : ℕ) := if p=2 ∨ p=3 then p^3 else p
def weight (p : ℕ) := if p=2 ∨ p=3 then p else 1

instance nz_modulus (p : ℕ) [NeZero p] : NeZero (modulus p) := by
  unfold modulus
  split <;> infer_instance

theorem table_small {p : ℕ} (h : special p) (u : Bool) :
    hasSample (modulus p) (weight p) u := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> cases u
  · exact sample2
  · exact table_good (l := [10,13,30,23,50,33,70,3]) (by decide)
  · exact table_good (l := [0,80,0,10,0,0,0,0,0,0,20,0,40,0,0,0,0,0,0,50,0,70,0,0,0,0,0]) (by decide)
  · exact table_good (l := [10,0,0,0,0,0,0,20,0,40,0,0,0,0,0,0,50,0,70,0,0,0,0,0,0,80,0]) (by decide)
  · exact table_good (l := [11,30,1,10,31,51,13]) (by decide)
  · exact table_good (l := [10,41,1,23,31,30,61]) (by decide)
  · exact table_good (l := [92,40,1,10,71,81,122,70,11,74,20,61,21]) (by decide)
  · exact table_good (l := [10,91,41,12,70,81,42,20,52,111,11,40,21]) (by decide)
  · exact table_good (l := [141,80,1,10,31,122,44,61,151,40,20,42,171,50,100,52,101,51,41]) (by decide)
  · exact table_good (l := [10,34,101,161,102,21,40,20,141,31,50,100,131,171,32,41,121,80,12]) (by decide)
  · exact table_good (l := [301,110,1,10,61,111,231,52,140,331,20,141,70,210,15,81,50,251,152,311,321,11,292,241,41,180,31,21,90,30,53,170,181,60,161,71,165]) (by decide)
  · exact table_good (l := [10,131,211,202,13,140,22,20,341,70,210,251,102,50,261,72,103,11,1,311,282,141,180,321,301,90,30,361,170,231,60,192,291,271,71,110,122]) (by decide)

#print axioms table_small

end Line

end ThreeCubesResearch.QC
