import Dec28RelativeMoving

/-! Arbitrarily small relative sum error with a large moving divisor at every nonzero integer. -/
namespace ThreeCubesResearch.CubicBalance

open Filter CRSplit

theorem relative {n L : ℤ} (hn : n≠0) (pL : 0<L) (B : ℤ) :
    ∃ Y d X Z : ℤ, Y^3-n=d*(X^2-X*Z+Z^2) ∧
      B<d ∧ L*d<Y ∧ L*|X+Z-d| <d := by
  obtain ⟨a,b,c,pa,g,w⟩ := shifted hn 7
  obtain ⟨F,he⟩ := guard_poly n a b c
  have nz : F.eval 0 ≠ 0 := by simpa [he,curve] using g
  obtain ⟨u,v,J,pu,pv,nj,fit,cp⟩ := dilate (s:=6) (h:=27*n^2)
    (H:=3456*n^2) (a:=a^3) (by decide) F nz (by positivity) pL
    (by positivity) (by positivity)
  have h := curve_growth a b c u
  have p : 0<a*u^2 := by positivity
  rw [show a^3*u^6=(a*u^2)^3 by ring] at fit
  obtain ⟨i,div,big,hi,hw⟩ := multiple_in
    ((beyond h (by decide) p (80*(|n| +2))).and
      ((high_eventually p pv hn h L).and (close_eventually p h fit))) nj
  have com := cp i div
  rw [he] at com
  exact (frame_for_row (w _) big).approximate com hi hw B

#print axioms relative

end ThreeCubesResearch.CubicBalance
