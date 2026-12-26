import Dec26CubicReciprocity

/-! Cubic symbols in arbitrary reduction fields, including the exceptional
small residue field at two. -/
namespace ThreeCubesResearch.InertSymbol
open EisensteinResidual CubicJacobi CubicFrobenius QuadraticAlgebra

def Inert (q : ℕ) := q.Prime ∧ q%3=2

def Symbol (q : ℕ) (C A : Eis) : Prop := A^3=1 ∧
  ∀ {F : Type} [Field F] [CharP F q] (f : Eis →+* F), (f C)^exponent q=f A

variable {C A B E : Eis} {q : ℕ}

theorem mul (h : Symbol q C A) (k : Symbol q B E) : Symbol q (C*B) (A*E) := by
  refine ⟨by rw [mul_pow,h.1,k.1,one_mul],?_⟩
  intro F _ _ f
  rw [map_mul,mul_pow,h.2 f,k.2 f,map_mul]

theorem conj (h : Symbol q C A) : Symbol q (star C) (star A) := by
  refine ⟨by rw [←star_pow,h.1,star_one],?_⟩
  intro F _ _ f
  exact h.2 (f.comp (starRingEnd Eis))

theorem image {F : Type} [Field F] (f : Eis →+* F) (C : Eis) :
    f C = (C.re:F)+(C.im:F)*f root := by
  have he : C=(C.re:Eis)+(C.im:Eis)*root := by ext <;> simp [root]
  exact (congrArg f he).trans (by rw [map_add,map_mul,map_intCast,map_intCast])

theorem nonzero {F : Type} [Field F] [CharP F q] (f : Eis →+* F)
    (h : ¬(q:ℤ)∣C.norm) : f C≠0 := by
  have hz : (C.norm:F)≠0 := mt (CharP.intCast_eq_zero_iff F q _).mp h
  have he : (C.norm:Eis) = C * star C := by
    simpa using algebraMap_norm_eq_mul_star C
  intro hc
  apply hz
  rw [←map_intCast f,he,map_mul,hc,zero_mul]

theorem fixed {F : Type} [Field F] [CharP F q] (iq : Inert q)
    {t : F} (ht : t≠0) (he : t^q=t) : t^exponent q=1 := by
  let : Fact q.Prime := ⟨iq.1⟩
  have h : t^(q-1)=1 := by
    apply mul_right_cancel₀ ht
    rw [←pow_succ,Nat.sub_add_cancel iq.1.pos,he,one_mul]
  rw [(exponents iq.2).2,pow_mul,h,one_pow]

theorem real (iq : Inert q) (hn : ¬(q:ℤ)∣C.norm) (h : (q:ℤ)∣C.im) :
    Symbol q C 1 := by
  let : Fact q.Prime := ⟨iq.1⟩
  refine ⟨one_pow _,?_⟩
  intro F _ _ f
  rw [map_one]
  apply fixed iq (nonzero f hn)
  rw [image f,(CharP.intCast_eq_zero_iff F q _).mpr h,zero_mul,add_zero,
    ←frobenius_def,map_intCast]

theorem power (iq : Inert q) {F : Type} [Field F] [CharP F q] (f : Eis →+* F)
    (B : Eis) : (f B)^(q^2)=f B := by
  let : Fact q.Prime := ⟨iq.1⟩
  have h3 : (f root)^3=1 := by rw [←map_pow,primitive_root.pow_eq_one,map_one]
  have he : (f root)^(q^2)=f root := by
    rw [← (exponents iq.2).1,pow_succ,pow_mul,h3,one_pow,one_mul]
  rw [image f,sq,pow_mul,←frobenius_def,←frobenius_def]
  simp only [map_add,map_intCast,map_mul]
  rw [frobenius_def,frobenius_def,←pow_mul,←sq,he]

theorem cube (iq : Inert q) (hn : ¬(q:ℤ)∣(B^3).norm) :
    Symbol q (B^3) 1 := by
  refine ⟨one_pow _,?_⟩
  intro F _ _ f
  have h := nonzero f hn
  rw [map_pow] at h
  have nz : f B ≠ 0 := by intro he;rw [he,zero_pow (by decide : (3:ℕ)≠0)] at h;exact h rfl
  rw [map_pow,map_one,←pow_mul]
  apply mul_right_cancel₀ nz
  rw [←pow_succ,(exponents iq.2).1,power iq,one_mul]

theorem unique (iq : Inert q) (h : Symbol q C A) (ht : Symbol q C 1) :
    A=1 := by
  let : Fact q.Prime := ⟨iq.1⟩
  obtain ⟨f⟩ := reduction iq.2
  apply faithful iq.2 f h.1
  rw [←h.2 f,ht.2 f,map_one]

theorem trivial (iq : Inert q) (hn : ¬(q:ℤ)∣C.norm)
    (im : (q:ℤ)∣(C*C).im) (h : Symbol q C A) : A=1 := by
  have hx : ¬(q:ℤ)∣(C*C).norm := by
    rw [map_mul]
    exact fun he => ((Nat.prime_iff_prime_int.mp iq.1).dvd_or_dvd he).elim hn hn
  have ha := unique iq (mul h h) (real iq hx im)
  have he := h.1
  rw [show A^3=A*A*A by ring,ha,one_mul] at he
  exact he

theorem parity (h : Symbol 2 C 1) : (2:ℤ)∣C.im := by
  obtain ⟨f⟩ := reduction (by decide : 2%3=2)
  have e : f C = 1 := by simpa [exponent] using h.2 f
  have g : f (star C)=1 := by simpa [exponent] using (conj h).2 f
  have d : C-star C=(C.im:Eis)*(1+2*root) := by ext <;> simp [root]; ring
  have he := congrArg f d
  have h2 : (2:AlgebraicClosure (ZMod 2)) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (AlgebraicClosure (ZMod 2)) 2
  rw [map_sub,e,g,sub_self,map_mul,map_intCast,map_add,map_mul,map_one,map_ofNat,h2,
    zero_mul,add_zero,mul_one] at he
  exact (CharP.intCast_eq_zero_iff _ 2 _).mp he.symm

end ThreeCubesResearch.InertSymbol
