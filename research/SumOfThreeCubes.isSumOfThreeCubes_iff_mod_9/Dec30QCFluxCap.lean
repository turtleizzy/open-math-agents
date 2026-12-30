import Dec30QCFluxKill

/-! A polynomial height calculus with additive exponents. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {z y c k p q t : ℚ} {T b h : ℕ}

def Cap (N : ℚ) (P : Poly) (i : ℕ) := mass 1 P ≤ N^i

theorem Cap.mono (hn : 1 ≤ N) (hp : Cap N P i) (h : i ≤ j) : Cap N P j :=
  le_trans hp (pow_le_pow_right₀ hn h)

theorem Cap.one (N : ℚ) : Cap N 1 0 := by simp [Cap]
theorem Cap.X (N : ℚ) : Cap N Polynomial.X 0 := by simp [Cap]
theorem Cap.C (ha : |a|≤N) : Cap N (Polynomial.C a) 1 := by simpa [Cap] using ha

theorem Cap.num (hn : 24 ≤ N) (j : ℕ) (hj : j ≤ 200) : Cap N (j:Poly) 2 := by
  rw [Cap,mass_nat]
  have : (j:ℚ) ≤ 200 := by exact_mod_cast hj
  nlinarith

theorem Cap.neg (h : Cap N P i) : Cap N (-P) i := by rwa [Cap,mass_neg]

theorem Cap.mul (h : Cap N P i) (g : Cap N Q j) : Cap N (P*Q) (i+j) := by
  rw [Cap,pow_add]
  exact prod_sup zero_le_one h g

theorem Cap.pow (h : Cap N P i) (j : ℕ) : Cap N (P^j) (i*j) := by
  rw [Cap,pow_mul]
  exact power_sup zero_le_one h j

theorem Cap.sum (hn : 24 ≤ N) (h : Cap N P i) (g : Cap N Q j) :
    mass 1 P+mass 1 Q ≤ N^(max i j+1) := by
  have hz : 1 ≤ N := by linarith
  have hu : mass 1 P ≤ N^(max i j) := h.mono hz (le_max_left _ _)
  have hv : mass 1 Q ≤ N^(max i j) := g.mono hz (le_max_right _ _)
  rw [pow_succ]
  linarith only [hu,hv,mul_le_mul_of_nonneg_left
    (show 2 ≤ N by linarith) (pow_nonneg (zero_le_one.trans hz) (max i j))]

theorem Cap.add (hn : 24 ≤ N) (h : Cap N P i) (g : Cap N Q j) :
    Cap N (P+Q) (max i j+1) := (mass_add zero_le_one _ _).trans (h.sum hn g)

theorem Cap.sub (hn : 24 ≤ N) (h : Cap N P i) (g : Cap N Q j) :
    Cap N (P-Q) (max i j+1) := (mass_sub zero_le_one _ _).trans (h.sum hn g)

theorem Cap.cubic (hn : 24 ≤ N) (hl : |l|≤N) (hm : |m|≤N)
    (hp : Cap N P i) (hq : Cap N Q i) : Cap N (E l m P Q) (3*i+20) := by
  have hg :=
    sub hn ((X N).mul hq) ((C hl).mul hp)
  have hj :=
    add hn ((C hm).mul hp) ((num hn 2 (by decide)).mul hq)
  apply ((add hn ((num hn 4 (by decide)).mul (hg.pow 3))
    (hp.mul (add hn (hp.pow 2) ((num hn 3 (by decide)).mul (hj.pow 2)))))).mono
    (by linarith : 1≤N)
  omega

#print axioms Cap.cubic


end
end Flux

end ThreeCubesResearch.QC
