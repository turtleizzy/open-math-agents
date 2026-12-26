import Dec26CyclicDescent

/-! Specialization includes the poles of the original rational pair. -/
namespace ThreeCubesResearch.CyclicField
open Polynomial CyclicNorm

theorem anisotropic {a b : ℚ} (h : form a b=0) : a=0 ∧ b=0 := by
  unfold form at h
  by_cases hb : b=0
  · rw [hb] at h
    exact ⟨by simpa using h,hb⟩
  let p : ℤ[X] := X^3-C 9*X-C 9
  have mon : p.Monic := by dsimp [p]; monicity!
  have he : (a/b)^3-9*(a/b)-9=0 := by field_simp; linear_combination h
  have hr : aeval (a/b) p=0 := by simpa [p,map_ofNat] using he
  obtain ⟨k,hk,_⟩ := exists_integer_of_is_root_of_monic mon hr
  change a/b=(k:ℚ) at hk
  rw [hk] at he
  have ki : k^3-9*k-9=0 := by exact_mod_cast he
  have div : (3:ℤ) ∣ k^3 := ⟨3*k+3,by linear_combination ki⟩
  obtain ⟨u,rfl⟩ := Int.prime_three.dvd_of_dvd_pow div
  have eq : (3*u)^3=27*u^3 := by ring
  omega

theorem normalize_section {f : ℚ[X]} (pf : Prime f) (s : Section f) :
    ∃ a b d : ℚ[X], (∀ t : ℚ, d.eval t ≠ 0) ∧ f*d^3=form a b := by
  obtain ⟨x,y,d,hd,e⟩ := s
  obtain ⟨a,b,ea,eb,unit⟩ := extract_gcd x y
  let g := gcd x y
  change x=g*a at ea
  change y=g*b at eb
  have h : g^3*form a b=f*d^3 := by
    rw [e,show form x y=form (g*a) (g*b) by rw [ea,eb]]
    unfold form
    ring
  obtain ⟨r,_,hr⟩ := strip_gcd pf hd h
  refine ⟨a,b,r,?_,hr.symm⟩
  intro t ht
  have hx : form (a.eval t) (b.eval t)=0 := by
    simpa [form,ht] using congrArg (eval t) hr
  obtain ⟨ha,hb⟩ := anisotropic hx
  obtain ⟨u,v,hv⟩ : IsCoprime a b := (gcd_isUnit_iff _ _).mp unit
  have he := congrArg (eval t) hv
  simp [ha,hb] at he

theorem all_specializations {f : ℚ[X]} {q : ℚ} (hi : Irreducible (liftQ f))
    (lf : f.leadingCoeff=q^3) (h : Pair f) (t : ℚ) : Represented (f.eval t) := by
  obtain ⟨a,b,d,hd,e⟩ := normalize_section (prime_base hi) (descend hi lf h)
  exact eval_form (hd t) e

theorem scaled_hard_obstruction {n z r : ℤ} {f : ℚ[X]} {q t : ℚ}
    (lf : f.leadingCoeff=q^3) (h : Pair f) (hn : 3 ∣ n) (h9 : ¬9 ∣ n) (hr : ¬3 ∣ r)
    (ev : (n:ℚ)*r^3=f.eval t+(z:ℚ)^3) : ¬Irreducible (liftQ f) := by
  intro hi
  obtain ⟨a,b,hab⟩ := all_specializations hi lf h t
  rw [hab] at ev
  have ev' : ((n*r^3:ℤ):ℚ)=form a b+(z:ℚ)^3 := by push_cast; exact ev
  have d := rational_pair (dvd_mul_of_dvd_left hn (r^3)) ev'
  exact h9 ((Int.prime_three.coprime_iff_not_dvd.mpr hr).pow_left (m:=2) |>.pow_right
    (n:=3) |>.dvd_of_dvd_mul_right d)

theorem polynomial_coordinate {T H A B D : ℚ[X]} {t : ℚ} {n z : ℤ}
    (deg : T.degree < (H^3).degree) (den : D ≠ 0)
    (eq : A^3+B^3+(H*D)^3=T*D^3)
    (ht : T.eval t=(n:ℚ)) (hz : H.eval t=(z:ℚ)) (hn : 3 ∣ n) (h9 : ¬9 ∣ n) :
    ¬Irreducible (liftQ (T-H^3)) := by
  have lf : (T-H^3).leadingCoeff=(-H.leadingCoeff)^3 := by
    rw [leadingCoeff_sub_of_degree_lt' deg,leadingCoeff_pow]; ring
  have pair : Pair (T-H^3) := ⟨A,B,D,den,by linear_combination eq⟩
  apply scaled_hard_obstruction (t:=t) (r:=1) (z:=z) lf pair hn h9 (by decide)
  simp only [eval_sub,eval_pow,ht,hz,Int.cast_one]
  ring

end ThreeCubesResearch.CyclicField
