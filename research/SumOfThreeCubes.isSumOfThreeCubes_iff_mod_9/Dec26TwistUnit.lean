import Dec26TwistSplice

/-! For a unit congruent to −1 modulo nine, select the two matching
nonzero coordinates at three before interpolating with infinity. -/
namespace ThreeCubesResearch.TwistSeed
open Polynomial FiniteDenominators SeedCoefficients CubicPath

private theorem adjust (n : ℤ) (hn : n%9=8) :
    ∃ s t : ℤ, ¬3 ∣ s ∧ n*s^3 = 1+27*t := by
  rcases show n%27=8 ∨ n%27=17 ∨ n%27=26 by omega with h|h|h
  · exact ⟨-4,(n*(-4)^3-1)/27,by decide,by norm_num; omega⟩
  · exact ⟨-7,(n*(-7)^3-1)/27,by decide,by norm_num; omega⟩
  · exact ⟨-1,(n*(-1)^3-1)/27,by decide,by norm_num; omega⟩

private def mark (t s : ℤ) : Point ℤ :=
  ![-243*t^4-1944*t^3+2970*t^2+384*t+49,
    243*t^4+1944*t^3+2214*t^2-192*t-49,
    -2916*t^3-756*t^2-780*t-28,(324*t^3-1188*t^2+60*t-28)*s]

theorem unit_seed {n m : ℤ} (hn : n%9=8) (hm : IsCoprime 3 m) :
    ∃ x y z d : ℤ, x^3+y^3+z^3=n*d^3 ∧ IsCoprime 3 d ∧ IsCoprime d z ∧
      IsCoprime m x ∧ m∣y ∧ m∣d ∧ m∣z+x ∧ ¬3∣x ∧ 3∣x-y := by
  obtain ⟨s,t,hs,he⟩ := adjust n hn
  let F := lifted (seed 0) n s
  have ev (k : ℤ) (i : Fin 4) : atParam F k i =
      (poly (family1 i)).eval (n*(s*k)^3) * (if i=3 then s*k else 1) := by
    change (lifted (fun i => poly (family1 i)) n s i).eval k = _
    by_cases h : i=3 <;> simp [lifted,eval_comp,h]
  have hF (k : ℤ) : On n (atParam F k) := by
    unfold On
    rw [ev,ev,ev,ev]
    simp [poly,family1,List.foldl]
    ring
  have h0 : atParam F 0=infinity 85184 := by
    funext i
    rw [ev]
    fin_cases i <;> simp [poly,family1,List.foldl,infinity]
  have h1 : atParam F 1=scale 2187 (mark t s) := by
    funext i
    rw [ev,mul_one,he]
    fin_cases i <;> simp [poly,family1,List.foldl,scale,mark] <;> ring
  have h3 : IsCoprime 3 (mark t s 3) := by
    apply IsCoprime.mul_right _ (Int.prime_three.coprime_iff_not_dvd.mpr hs)
    apply Int.prime_three.coprime_iff_not_dvd.mpr
    omega
  have hG : Good (mark t s) := by
    simp [Good,mark]
    omega
  obtain ⟨Q,eq,cd,hc,cx,dy,dd,ds,h⟩ :=
    via_pair (mark t s) 85184 2187 (by decide) (by decide) hF h0 h1 h3 hm (first_bound 0 n s)
  refine ⟨Q 1,Q 2,Q 0,Q 3,?_,cd,hc.symm,cx,dy,dd,ds,h hG⟩
  unfold On at eq
  linear_combination eq

#print axioms unit_seed
end ThreeCubesResearch.TwistSeed
