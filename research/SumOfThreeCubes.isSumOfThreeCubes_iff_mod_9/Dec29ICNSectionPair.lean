import Dec29ICNSectionDivisor

/-! A simultaneous norm condition uniform over all degrees and denominators. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section
open Polynomial

structure Primitive (x y z d : P) : Prop where
  identity : x^3+y^3+z^3=X*d^3
  regular : ∀ p : P, Prime p → p ∣ d → p ∣ x → p ∣ y → p ∣ z → False

theorem Primitive.rotate {x y z d : P} (s : Primitive x y z d) : Primitive y z x d :=
  ⟨by linear_combination s.identity,fun p hp hd hy hz hx => s.regular p hp hd hx hy hz⟩

theorem Primitive.pair {x y z d : P} (s : Primitive x y z d) (ha : x+y≠0) :
    Split (x+y) := by
  apply split_product (S:=x+y+z) (D:=d) (B:=3*((y+z)*(z+x))) ha
  · linear_combination -s.identity
  intro p hp hxy hd hq
  have hz : p ∣ z := by
    apply hp.dvd_of_dvd_pow (n:=3)
    rw [show z^3=X*d^3-(x+y)*(x^2-x*y+y^2) by linear_combination s.identity]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow hd (by decide)) _) (dvd_mul_of_dvd_left hxy _)
  have nz : ¬p ∣ 3 := by
    intro h
    have hu : IsUnit (3:P) := by
      rw [show (3:P)=C (3:ℚ) by rw [map_ofNat]]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
    exact hp.not_isUnit (isUnit_of_dvd_unit h hu)
  rcases hp.dvd_mul.mp ((hp.dvd_mul.mp hq).resolve_left nz) with h|h
  · have hy := (dvd_add_left hz).mp h
    exact s.regular p hp hd ((dvd_add_left hy).mp hxy) hy hz
  · have hx := (dvd_add_right hz).mp h
    exact s.regular p hp hd hx ((dvd_add_right hx).mp hxy) hz

def Shares (n x y : ℚ) : Prop :=
  ∃ q a b c d e f : ℚ, x=q*norm n a b c ∧ y=q*norm n d e f

theorem split_specialize {g : P} (s : Split g) (p : ℚ) :
    ∃ a b c : ℚ, g.eval 0 ≠ 0 → g.eval p=g.eval 0 * norm p a b c := by
  obtain ⟨k,a,b,c,h⟩ := s
  refine ⟨a.eval p/a.eval 0,b.eval p/a.eval 0,c.eval p/a.eval 0,?_⟩
  rw [h]
  simp only [norm,eval_mul,eval_pow,eval_C,eval_X,eval_sub,eval_add,eval_ofNat]
  intro hn
  have an : a.eval 0 ≠ 0 := by intro ha; simp [ha] at hn
  field_simp
  ring

theorem Primitive.bridge {x y z d : P} (s : Primitive x y z d) (hy : y.eval 0=0)
    (n : ℚ) : Shares n (x.eval n + y.eval n) (y.eval n + z.eval n) := by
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
  have xu : (x+y).eval 0 ≠ 0 := by simpa [hy]
  have yu : (y+z).eval 0 ≠ 0 := by simpa [hy,hxz]
  obtain ⟨a,b,c,h⟩ := split_specialize (s.pair (fun q => xu (by simp [q]))) n
  obtain ⟨l,m,r,i⟩ := split_specialize (s.rotate.pair (fun q => yu (by simp [q]))) n
  specialize h xu
  specialize i yu
  simp only [eval_add,hy,hxz,zero_add,add_zero] at h i
  exact ⟨x.eval 0,a,b,c,-l,-m,-r,h,by rw [i];unfold norm;ring⟩

theorem Primitive.specialization {x y z d : P} (s : Primitive x y z d) (n : ℚ) :
    Shares n (x.eval n+y.eval n) (y.eval n+z.eval n) ∨
    Shares n (y.eval n+z.eval n) (z.eval n+x.eval n) ∨
    Shares n (z.eval n+x.eval n) (x.eval n+y.eval n) := by
  have h0 := congrArg (eval 0) s.identity
  simp only [eval_add,eval_pow,eval_mul,eval_X,zero_mul] at h0
  by_cases hy : y.eval 0=0
  · exact .inl (s.bridge hy n)
  by_cases hz : z.eval 0=0
  · exact .inr (.inl (s.rotate.bridge hz n))
  by_cases hx : x.eval 0=0
  · exact .inr (.inr (s.rotate.rotate.bridge hx n))
  exact ((fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) _ _ _ hx hy
    (neg_ne_zero.mpr hz) (by linear_combination h0)).elim

#print axioms Primitive.pair
#print axioms split_specialize
#print axioms Primitive.specialization
end ThreeCubesResearch.ICN.Section
