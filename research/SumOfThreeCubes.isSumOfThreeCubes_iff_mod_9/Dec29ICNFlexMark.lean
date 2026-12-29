import Dec29ICNFlexPair

/-! Passing from a rational section to the two marked ratios in a field containing ω. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section.Flex
open Polynomial
variable {K : Type*} [Field K] [CharZero K] {r : K}

def Test (r : K) (n x y : ℤ) :=
  Shares (n:K) (x+r*y) (x+y)
def Both (r : K) (n x y z : ℤ) := Test r n x y ∧ Test r n z y

theorem from_rat (hr : IsPrimitiveRoot r 3) {x y z d : P} {n a b : ℤ}
    (hd : x^3+y^3+z^3=X*d^3) (hx0 : x.eval 0≠0) (hy0 : y.eval 0=0)
    (u : d.eval (n:ℚ)≠0) (e : x.eval (n:ℚ)=d.eval (n:ℚ)*a) (f : y.eval (n:ℚ)=d.eval (n:ℚ)*b) :
    Test r n a b := by
  let φ := algebraMap ℚ K
  have ev (g : P) (j : ℤ) : (g.map φ).eval (j:K) = φ (g.eval (j:ℚ)) := by
    simp
  have ev0 (g : P) : (g.map φ).eval 0 = φ (g.eval 0) := by
    simp
  refine value (x:=x.map φ) (y:=y.map φ) (z:=z.map φ) (d:=d.map φ)
    hr ?_ ?_ ?_ (n:K) (a:K) (b:K) ?_ ?_ ?_
  · simpa using congrArg (Polynomial.map φ) hd
  · rw [ev0]
    exact (_root_.map_ne_zero φ).mpr hx0
  · rw [ev0,hy0,map_zero]
  · rw [ev]
    exact (_root_.map_ne_zero φ).mpr u
  · rw [ev,e,ev,map_mul,map_intCast]
  · rw [ev,f,ev,map_mul,map_intCast]

theorem both (hr : IsPrimitiveRoot r 3) {x y z d : P} {n a b c : ℤ}
    (s : Section.Primitive x y z d) (h : Gives n a b c x y z d) (hy : y.eval 0=0) :
    Both r n a b c := by
  have h0 := congrArg (eval 0) s.identity
  simp only [eval_add,eval_pow,eval_mul,eval_X,hy] at h0
  have hxz : z.eval 0 = -x.eval 0 :=
    (show Odd 3 by decide).pow_injective (by linear_combination h0)
  have hx : x.eval 0 ≠ 0 := by
    intro bad
    have hd := congrArg (eval 0) (congrArg Polynomial.derivative s.identity)
    simp [derivative_mul,derivative_pow,bad,hy,hxz] at hd
    apply s.regular X prime_X <;> rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    · exact by_contra fun nz => pow_ne_zero 3 nz hd.symm
    · exact bad
    · exact hy
    · rw [hxz,bad,neg_zero]
  have hz : z.eval 0 ≠ 0 := hxz.symm ▸ neg_ne_zero.mpr hx
  exact ⟨from_rat hr h.identity hx hy h.finite h.first h.second,
    from_rat hr (z:=x) (by linear_combination h.identity) hz hy h.finite h.third h.second⟩

theorem rotate {x y z d : P} {n a b c : ℚ}
    (h : Gives n a b c x y z d) : Gives n b c a y z x d :=
  ⟨by linear_combination h.identity,h.finite,h.second,h.third,h.first⟩

theorem marks (hr : IsPrimitiveRoot r 3) {a b c : ℤ} (h : Hit a b c) :
    Both r (sum a b c) a b c ∨ Both r (sum a b c) b c a ∨ Both r (sum a b c) c a b := by
  obtain ⟨p,q,s,w,h⟩ := h
  obtain ⟨x,y,z,d,u,v⟩ := primitive h
  have h0 := congrArg (eval 0) v.identity
  simp only [eval_add,eval_pow,eval_mul,eval_X,zero_mul] at h0
  by_cases hy : y.eval 0=0
  · exact .inl (both hr v u hy)
  by_cases hz : z.eval 0=0
  · exact .inr (.inl (both hr v.rotate (rotate u) hz))
  by_cases hx : x.eval 0=0
  · exact .inr (.inr (both hr v.rotate.rotate (rotate (rotate u)) hx))
  exact ((fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) _ _ _ hx hy
    (neg_ne_zero.mpr hz) (by linear_combination h0)).elim

#print axioms from_rat
#print axioms both
#print axioms marks
end ThreeCubesResearch.ICN.Section.Flex
