import Dec26Image63Split

/-! The split-prime character of a normalized Eisenstein integer and
its triviality whenever the square reduces to a rational scalar. -/
namespace ThreeCubesResearch.SplitSymbol
open QuadraticAlgebra EisensteinResidual CubicFrobenius PrimeImage

def Split (q : ℕ) (C A : Eis) : Prop := A^3=1 ∧
  ∀ {F : Type} [Field F] [CharP F q] (f : Eis →+* F),
    f A * ((C.norm:F)*f C)^((q-1)/3)=1

variable {C D A B : Eis} {q : ℕ}

theorem mul (h : Split q C A) (k : Split q D B) :
    Split q (C*D) (A*B) := by
  refine ⟨by rw [mul_pow,h.1,k.1,one_mul],?_⟩
  intro F _ _ f
  rw [map_mul,map_mul,map_mul,Int.cast_mul,
    mul_mul_mul_comm (C.norm:F) (D.norm:F),mul_pow,mul_mul_mul_comm,h.2 f,k.2 f,one_mul]

theorem conj (h : Split q C A) : Split q (star C) (star A) := by
  refine ⟨by rw [←star_pow,h.1,star_one],?_⟩
  intro F _ _ f
  rw [QuadraticAlgebra.norm_star]
  exact h.2 (f.comp (starRingEnd Eis))

variable [hq : Fact q.Prime]
theorem real (sq : q%3=1) (hn : ¬(q:ℤ)∣C.norm) (hi : (q:ℤ)∣C.im) :
    Split q C 1 := by
  refine ⟨one_pow _,?_⟩
  intro F _ _ f
  have zero := (CharP.intCast_eq_zero_iff F q _).mpr hi
  have hz := InertSymbol.nonzero f hn
  have e : f C=(C.re:F) := by rw [InertSymbol.image f,zero,zero_mul,add_zero]
  have ne : (C.norm:F)=(f C)^2 := by
    rw [e,norm_formula]
    push_cast
    rw [zero,mul_zero,sub_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero]
  have he : 3*((q-1)/3)=q-1 := by omega
  rw [map_one,one_mul,ne,←pow_succ,←pow_mul,he]
  apply mul_right_cancel₀ hz
  rw [←pow_succ,Nat.sub_add_cancel hq.out.pos,one_mul,e,←frobenius_def,map_intCast]

theorem trivial (sq : q%3=1) (hn : ¬(q:ℤ)∣C.norm) (hi : (q:ℤ)∣(C*C).im)
    (h : Split q C A) : A=1 := by
  obtain ⟨f⟩ := split_reduction sq
  have hx : ¬(q:ℤ)∣(C*C).norm := by
    rw [map_mul]
    exact fun he => ((Nat.prime_iff_prime_int.mp hq.out).dvd_or_dvd he).elim hn hn
  have e := (real sq hx hi).2 f
  rw [map_one,one_mul] at e
  have d := (mul h h).2 f
  rw [e,mul_one] at d
  have eq := split_faithful sq f (mul h h).1 d
  have ha := h.1
  rw [show A^3=A*A*A by ring,eq,one_mul] at ha
  exact ha

theorem jacobi {p : ℕ} [Fact p.Prime] (ne : p≠q) (sq : q%3=1)
    {χ : MulChar (ZMod p) Eis} (ho : orderOf χ=3) :
    Split q (jacobiSum χ χ) (χ q) := by
  refine ⟨char_cube ho (separated ne),?_⟩
  intro F _ _ f
  rw [CubicJacobi.norm_sum ho,Int.cast_natCast]
  exact split_reciprocity ne sq f ho

end ThreeCubesResearch.SplitSymbol
