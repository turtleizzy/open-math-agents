import Dec26CharacterPower

/-! Recover the exponent of the local cube root directly by integer remainders. -/
namespace ThreeCubesResearch.CubicPower
open EisensteinResidual QuadraticAlgebra CubicJacobi CubicLocal

def pick (q : ℕ) (P : Eis) : ℤ :=
  if (q:ℤ) ∣ P.im then 0 else if (q:ℤ) ∣ P.re then -1 else 1

def digit (q : ℕ) (C : Eis) : ℤ :=
  if q = 3 then
    if 9 ∣ C.im then 0 else if 9 ∣ C.im-3*C.re then 1 else -1
  else if q%3=1 then pick q (C^exponentAt q) else -pick q (C^exponentAt q)

variable {q : ℕ} {A P C : Eis}
variable {F : Type} [Field F] [CharP F q]

lemma line_zero (hp : q.Prime) (ne : q≠3) (f : Eis →+* F)
    (h : f P = f A * f (star P))
    {x : ℤ} {U : Eis} (he : P-A*star P=(x:Eis)*U) (hn : U.norm=3) :
    (q:ℤ) ∣ x := by
  have nu : ¬(q:ℤ)∣U.norm := by
    rw [hn]
    exact_mod_cast (mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ne)
  have hh := congrArg f he
  rw [map_sub,map_mul,h,sub_self,map_mul,map_intCast] at hh
  exact (CharP.intCast_eq_zero_iff F q x).mp ((mul_eq_zero.mp hh.symm).resolve_right
    (InertSymbol.nonzero f nu))

lemma not_both (hn : ¬(q:ℤ)∣P.norm) (hi : (q:ℤ)∣P.im) (hr : (q:ℤ)∣P.re) : False := by
  rw [norm_formula] at hn
  exact hn (dvd_add (dvd_sub (dvd_pow hr (by decide)) (dvd_mul_of_dvd_left hr _))
    (dvd_pow hi (by decide)))

lemma read_power (hp : q.Prime) (ne : q≠3) (hn : ¬(q:ℤ)∣P.norm) (ha : A^3=1)
    (f : Eis →+* F) (h : f P = f A * f (star P)) : pick q P = A.im := by
  obtain ⟨i,hi,rfl⟩ := primitive_root.eq_pow_of_pow_eq_one ha
  interval_cases i
  · have hd : (q:ℤ)∣P.im := line_zero (U:=1+2*root) hp ne f h
      (by ext <;> simp [root]; ring) (by decide +kernel)
    rw [pick,if_pos hd,pow_zero,im_one]
  · have hd : (q:ℤ)∣P.re-P.im := line_zero (U:=1-root) hp ne f h
      (by ext <;> simp [root]) (by decide +kernel)
    have ni : ¬(q:ℤ)∣P.im := fun h => not_both hn h (by simpa using dvd_add hd h)
    have nr : ¬(q:ℤ)∣P.re := fun h => ni (by simpa using dvd_sub h hd)
    rw [pick,if_neg ni,if_neg nr,pow_one]
    rfl
  · have hd : (q:ℤ)∣P.re := line_zero (U:=2+root) hp ne f h
      (by ext <;> simp [root,pow_two]; ring) (by decide +kernel)
    have ni : ¬(q:ℤ)∣P.im := fun h => not_both hn h hd
    rw [pick,if_neg ni,if_pos hd]
    decide +kernel

lemma ramified_digit (hn : ¬3∣C.norm) (h : RamifiedSymbol.Ramified C A) :
    digit 3 C=A.im := by
  have ni := RamifiedSymbol.primary h
  have nr : ¬3∣C.re := fun he => not_both (q:=3) hn ni he
  have hh := Int.modEq_iff_dvd.mp h.2
  rw [digit,if_pos rfl]
  obtain ⟨i,hi,rfl⟩ := primitive_root.eq_pow_of_pow_eq_one h.1
  interval_cases i
  · rw [pow_zero,im_one] at hh ⊢
    simp only [mul_zero,zero_sub,dvd_neg] at hh
    rw [if_pos hh]
  · rw [show (root^1).im=1 by decide +kernel] at hh ⊢
    rw [mul_one] at hh
    split_ifs <;> omega
  · rw [show (root^2).im= -1 by decide +kernel] at hh ⊢
    rw [mul_neg_one] at hh
    split_ifs <;> omega

theorem digit_value (hp : q.Prime) (hn : ¬(q:ℤ)∣C.norm) (h : Value q C A) :
    digit q C=A.im := by
  by_cases hq : q=3
  · subst q
    exact ramified_digit hn (by simpa [Value] using h)
  let : Fact q.Prime := ⟨hp⟩
  obtain ⟨F,ff,cp,f,hf⟩ := field_relation hq hn h
  have np : ¬(q:ℤ)∣(C^exponentAt q).norm := by
    rw [map_pow]
    exact fun hc => hn ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hc)
  have hu : (orient q A)^3=1 := by
    unfold orient
    split
    · exact cube_one h
    · rw [←star_pow,cube_one h,star_one]
  have he := read_power hp hq np hu f hf
  rw [digit,if_neg hq]
  unfold orient at he
  split_ifs at he ⊢
  · exact he
  · rw [he,im_star,neg_neg]

#print axioms digit_value
end ThreeCubesResearch.CubicPower
