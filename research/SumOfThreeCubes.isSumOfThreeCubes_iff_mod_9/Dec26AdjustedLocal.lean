import Dec26JacobiTrace

/-! One local quantity at every rational prime. At a common prime we
retain the two valuations and both prime-to-q parts, so the rule is
multiplicative without requiring coprimality of the two arguments. -/

namespace ThreeCubesResearch.AdjustedCubic
open EisensteinResidual QuadraticAlgebra CubicLocal CubicPower

def N (C : Eis) : ℕ := C.norm.natAbs

theorem N_cast (C : Eis) : (N C:ℤ)=C.norm :=
  Int.natAbs_of_nonneg (EisensteinResidual.norm_nonneg C)

theorem N_mul (C D : Eis) : N (C*D)=N C*N D := by
  simp only [N,map_mul,Int.natAbs_mul]

theorem N_star (C : Eis) : N (star C)=N C := by
  rw [N, QuadraticAlgebra.norm_star];rfl

def Rel (m q : ℕ) (C A : Eis) : Prop :=
  ∀ f : Eis →+* ZMod q, f C≠0 →
    f A * (((ordCompl[q] (N C) : ℕ) : ZMod q)*f C)^(((q-1)/3)*m.factorization q) =
      ((ordCompl[q] m : ℕ) : ZMod q)^(((q-1)/3)*(N C).factorization q)

def Rule (m q : ℕ) (C A : Eis) : Prop :=
  A^3=1 ∧ if q∣N C then q%3=1 ∧ Rel m q C A
          else ∃ B, Value q C B ∧ A=B^(m.factorization q)

variable {m q : ℕ} {C D A B : Eis}

lemma regular_rule (hn : ¬q∣N C) (h : Value q C B) :
    Rule m q C (B^(m.factorization q)) := by
  refine ⟨?_,by rw [if_neg hn];exact ⟨B,h,rfl⟩⟩
  rw [← pow_mul,mul_comm,pow_mul,cube_one h,one_pow]

lemma Rule.rel (hp : q.Prime) (sq : q%3=1) (h : Rule m q C A) : Rel m q C A := by
  by_cases hn : q∣N C
  · exact ((if_pos hn).mp h.2).2
  obtain ⟨B,hb,rfl⟩ := (if_neg hn).mp h.2
  let : Fact q.Prime := ⟨hp⟩
  have ne : q≠3 := by omega
  have k : SplitSymbol.Split q C B := by simpa [Value,ne,sq] using hb
  intro f _
  have hnc : (N C:ZMod q)=(C.norm:ZMod q) := by rw [←Int.cast_natCast,N_cast]
  rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ hp).mpr (Or.inr hn),hnc,
    Nat.factorization_eq_zero_of_not_dvd hn,mul_zero,pow_zero,
    map_pow,pow_mul,←mul_pow,k.2 f,one_pow]

lemma Rule.mul (hp : q.Prime) (nc : N C≠0) (nd : N D≠0)
    (a : Rule m q C A) (b : Rule m q D B) : Rule m q (C*D) (A*B) := by
  refine ⟨by rw [mul_pow,a.1,b.1,one_mul],?_⟩
  split_ifs with hv
  · have sq : q%3=1 := by
      rw [N_mul] at hv
      rcases hp.dvd_mul.mp hv with h|h
      · exact ((if_pos h).mp a.2).1
      · exact ((if_pos h).mp b.2).1
    refine ⟨sq,?_⟩
    intro f nf
    let : Fact q.Prime := ⟨hp⟩
    rw [map_mul] at nf
    have x := a.rel hp sq f (left_ne_zero_of_mul nf)
    have y := b.rel hp sq f (right_ne_zero_of_mul nf)
    rw [map_mul,map_mul,N_mul,Nat.ordCompl_mul,Nat.cast_mul,Nat.factorization_mul nc nd,
      Finsupp.add_apply,mul_add,pow_add, mul_mul_mul_comm
        ((ordCompl[q] (N C):ℕ):ZMod q) ((ordCompl[q] (N D):ℕ):ZMod q),
      mul_pow,mul_mul_mul_comm (f A) (f B),x,y]
  · rw [N_mul] at hv
    obtain ⟨U,hu,hau⟩ := (if_neg (fun h => hv (dvd_mul_of_dvd_left h _))).mp a.2
    obtain ⟨V,hv',hbv⟩ := (if_neg (fun h => hv (dvd_mul_of_dvd_right h _))).mp b.2
    exact ⟨U*V,CubicLocal.mul hu hv',by rw [hau,hbv,mul_pow]⟩

lemma Rule.conj (a : Rule m q C A) : Rule m q (star C) (star A) := by
  refine ⟨by rw [←star_pow,a.1,star_one],?_⟩
  rw [N_star]
  by_cases h : q∣N C
  · obtain ⟨sq,hv⟩ := (if_pos h).mp a.2
    rw [if_pos h]
    refine ⟨sq,?_⟩
    intro f nf
    rw [N_star]
    exact hv (f.comp (starRingEnd Eis)) nf
  · obtain ⟨U,hu,hau⟩ := (if_neg h).mp a.2
    rw [if_neg h]
    exact ⟨star U,CubicLocal.conj hu,by rw [hau,star_pow]⟩

#print axioms Rule.mul
#print axioms Rule.conj
end ThreeCubesResearch.AdjustedCubic
