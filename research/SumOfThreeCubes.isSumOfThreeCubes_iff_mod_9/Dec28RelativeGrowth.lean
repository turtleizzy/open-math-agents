import Dec28RelativeTwist

/-! Moving the quadratic starting point and computing the first three leading coefficients. -/
namespace ThreeCubesResearch.CubicBalance

open Dickson (Lead)
open Filter CRSplit

variable {n a b c u : ℤ} {k : ℕ → ℤ}

theorem lag {f : ℕ → ℤ} {j s : ℕ}
    (h : Lead j f a) (p : s≠0) : Lead (j+s) f 0 := by
  simpa using h.mul (Lead.small 1 p)

theorem curve_growth (a b c u : ℤ) :
    Lead 2 (fun i => curve a b c (u*i)) (a*u^2) := by
  have z : Lead 1 (fun i => u*i) u := by simpa using Lead.var.scale u
  simpa [curve] using (((z.pow 2).scale a).add
    (lag (z.scale b) one_ne_zero)).add (Lead.small c (by decide : 2≠0))

theorem raw_growth (n : ℤ) (h : Lead 2 k a) :
    Lead 8 (fun i => rawC n (k i)) (a^4) ∧
    Lead 6 (fun i => rawD n (k i)) (4*a^3) := by
  constructor
  · simpa [rawC] using (h.pow 4).add (lag (j:=2) (s:=6) (h.scale (8*n)) (by decide : 6≠0))
  simpa [rawD] using ((h.pow 3).sub (Lead.small n (by decide : 6≠0))).scale 4

theorem norm_growth (n v : ℤ) :
    Lead 6 (fun i => normSix n (v*i)) (27*n^2*v^6) := by
  have z : Lead 1 (fun i => v*i) v := by simpa using Lead.var.scale v
  simpa [normSix] using (Lead.small 1 (by decide : 6≠0)).add ((z.pow 6).scale (27*n^2))

theorem shifted (hn : n≠0) (M : ℕ) :
    ∃ a b c : ℤ, 0<a ∧ rawGuard n c ≠ 0 ∧
      ∀ i : ℤ, Full.TargetRow n 1 1 0 0 M (curve a b c i) := by
  obtain ⟨a,b,c,pa,h⟩ := Full.plain_progression hn M
  obtain ⟨j,hj⟩ := (beyond (curve_growth a b c 1) (by decide)
    (by positivity) (80*(|n| +2))).exists
  have h₀ : 80*(|n| +2)<a*(j:ℤ)^2+b*j+c := by simpa [curve] using hj
  refine ⟨a,2*a*j+b,a*(j:ℤ)^2+b*j+c,pa,guard_nonzero (h j) h₀,?_⟩
  intro i
  rw [show curve a (2*a*j+b) (a*(j:ℤ)^2+b*j+c) i=a*(i+j)^2+b*(i+j)+c by
    unfold curve;ring]
  exact h _

#print axioms shifted
#print axioms raw_growth

end ThreeCubesResearch.CubicBalance
