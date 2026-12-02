import ResidualWindow

/-! Generating rational endpoints uses integer Newton steps and Euclid's
algorithm. Soundness depends only on the verified endpoint signs,
determinants, and denominator coverage in ResidualWindow.valid. -/

namespace ThreeCubesResearch.ResidualCertificates
open ResidualWindow

private def approximate (value : ℕ) : ℕ → ℕ → ℕ
  | 0, guess => guess
  | n+1, guess => approximate value n ((2*guess+value/(guess^2))/3)

private def terms (limit : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _, _ => []
  | k+1, a, b, last, current =>
    if limit<current || b=0 then []
    else
      let h := a/b
      h :: terms limit k b (a%b) current (last+h*current)

def makeRow (limit m : ℕ) : Row :=
  let den := 100000000*(limit+1)^2
  let num := approximate (m*den^3) 28 (10*den)
  ⟨m, num/den, terms limit (4*(limit+2).log2+20) den (num%den) 0 1⟩

def validates (limit lo count : ℕ) :=
  (List.range count).all fun j => valid limit (makeRow limit (lo+j))

theorem excludes {limit lo count m : ℕ} (hlo : lo≤m) (hhi : m<lo+count)
    (ok : validates limit lo count=true) {z u : ℤ}
    (eqn : z^3+(m:ℤ)*u^3=114) (hlim : |u|≤limit) :
    ∀ x y : ℤ, x^3+y^3+z^3≠114 := by
  have mem : m-lo ∈ List.range count := List.mem_range.mpr (by omega)
  have row := List.all_eq_true.mp ok (m-lo) mem
  have r : valid (limit:ℤ) (makeRow limit m)=true := by
    simpa only [show lo+(m-lo)=m by omega] using row
  exact row_sound limit (makeRow limit m) r eqn hlim

end ThreeCubesResearch.ResidualCertificates
