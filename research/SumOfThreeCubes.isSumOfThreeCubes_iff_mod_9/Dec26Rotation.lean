import Dec26TameScaled

/-! The correction at a prime dividing the norm is the rotation which
returns the chosen primary associate to a fixed reference associate.
In one chart the linear factor is minus the trace. In the other it
is 9 times the imaginary coordinate. -/
namespace ThreeCubesResearch.AdjustedCubic
open EisensteinResidual QuadraticAlgebra CubicJacobi PrimeImage CubicPower TripleReciprocity

def shiftPlain (x y : ℤ) : ℕ := if 3∣y then 0 else if 3∣x then 1 else 2
def shiftPair (x y : ℤ) : ℕ := if 3∣y then 1 else if 3∣x then 2 else 0
def shift (x y : ℤ) : ℕ :=
  if 3∣x+y then shiftPlain (x-(x+y)/3) ((x+y)/3) else shiftPair x y

lemma rotate_plain (x y : ℤ) : root^(shiftPlain x y)*turn x y=plain x y := by
  unfold shiftPlain turn
  split_ifs <;> ext <;> simp [plain,factor,root,sq]

lemma rotate_pair (x y : ℤ) : root^(shiftPair x y)*turn x y=factor x y := by
  unfold shiftPair turn
  split_ifs <;> ext <;> simp [plain,factor,root,sq] <;> ring

lemma linear_identity (x y : ℤ) :
    ∃ u v : Eis, (linear x y:Eis) =
      u^3*(root^(shift x y)*chart x y) + v*star (root^(shift x y)*chart x y) := by
  unfold linear shift chart
  split_ifs
  · rw [rotate_plain]
    refine ⟨plain 1 2,-(plain 1 2)^3,?_⟩
    generalize (x+y)/3 = s
    ext <;> simp [plain,pow_succ] <;> ring
  · rw [rotate_pair]
    refine ⟨plain (-1) 0,plain (-1) 0,?_⟩
    ext <;> simp [factor,plain,pow_succ]
    ring

variable {q : ℕ} [hp : Fact q.Prime] {C A B : Eis}

lemma reduction (sq : q%3=1) (ad : Admissible C) : ∃ f : Eis →+* ZMod q, f C≠0 := by
  obtain ⟨f⟩ := split_reduction sq
  by_cases h : f C=0
  · refine ⟨f.comp (starRingEnd Eis),?_⟩
    change f (star C)≠0
    intro he
    obtain ⟨u,v,hc⟩ := ad.conjugates
    have hh := congrArg f hc
    simp [h,he] at hh
  · exact ⟨f,h⟩

lemma faithful (sq : q%3=1) (f : Eis →+* ZMod q)
    (ha : A^3=1) (hb : B^3=1) (he : f A=f B) : A=B := by
  have h : A*B^2=1 := by
    apply split_faithful sq f
    · rw [mul_pow,ha,←pow_mul,mul_comm 2,pow_mul,hb,one_pow,one_mul]
    · rw [map_mul,he,map_pow,←pow_succ',←map_pow,hb,map_one]
  calc
    A = A*B^3 := by rw [hb,mul_one]
    _ = B := by rw [pow_succ B 2,←mul_assoc,h,one_mul]

lemma linear_reduction (x y : ℤ) (f : Eis →+* ZMod q)
    (hn : q∣N (chart x y)) (nf : f (chart x y)≠0) :
    ∃ u : ZMod q, (linear x y:ZMod q)=u^3*(f root^(shift x y)*f (chart x y)) := by
  obtain ⟨u,v,e⟩ := linear_identity x y
  have hs : f (star (chart x y))=0 := by
    apply (mul_eq_zero.mp (show f (chart x y)*f (star (chart x y))=0 from ?_)).resolve_left nf
    rw [←map_mul,←algebraMap_norm_eq_mul_star]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (chart x y).norm q).mpr (Int.natCast_dvd.mpr hn)
  refine ⟨f u,?_⟩
  rw [←map_intCast f,e,star_mul,map_add,map_mul,map_mul,map_mul,map_mul,hs,zero_mul,
    mul_zero,add_zero,map_pow,map_pow]

#print axioms linear_reduction
end ThreeCubesResearch.AdjustedCubic
