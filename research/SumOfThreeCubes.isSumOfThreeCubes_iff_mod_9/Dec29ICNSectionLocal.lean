import Dec29ICNSectionClear

/-! At a prime occurring exactly once in the level, two unit norms with a
common scalar have a quotient which is a cube in the residue field. -/
namespace ThreeCubesResearch.ICN.Section

def Match {K : Type*} [CommRing K] (A B : K) : Prop := ∃ w : K, A = B*w^3

variable {p : ℕ} [hp : Fact p.Prime]

private theorem strip {A B : ZMod p} (_ha : A≠0) (hb : B≠0) (bad : ¬Match A B)
    {a d : ℤ} (eq : A*(d:ZMod p)^3=B*(a:ZMod p)^3) :
    (p:ℤ) ∣ a ∧ (p:ℤ) ∣ d := by
  by_cases hd : (d:ZMod p)=0
  · rw [hd,zero_pow (by decide),mul_zero] at eq
    refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ?_,
      (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd⟩
    by_contra hn
    exact (mul_ne_zero hb (pow_ne_zero 3 hn)) eq.symm
  exact (bad ⟨(a:ZMod p)/d,by rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero 3 hd),eq]⟩).elim

private def first (p t a b c : ℤ) :=
  p^2*a^3+t*b^3+p*t^2*c^3-3*p*t*a*b*c

private def second (p t a b c : ℤ) :=
  p*a^3+t*p^2*b^3+t^2*c^3-3*p*t*a*b*c

private theorem strip_all {A B t : ℤ} (ha : (A:ZMod p)≠0) (hb : (B:ZMod p)≠0)
    (ht : (t:ZMod p)≠0) (bad : ¬Match (A:ZMod p) B)
    {a b c d e f : ℤ} (eq : A*norm ((p:ℤ)*t) d e f=B*norm ((p:ℤ)*t) a b c) :
    (p:ℤ) ∣ a ∧ (p:ℤ) ∣ b ∧ (p:ℤ) ∣ c ∧ (p:ℤ) ∣ d ∧ (p:ℤ) ∣ e ∧ (p:ℤ) ∣ f := by
  have np : (p:ℤ)≠0 := by exact_mod_cast hp.out.ne_zero
  have eq0 : (A:ZMod p)*(d:ZMod p)^3=B*(a:ZMod p)^3 := by
    simpa [norm] using congrArg (Int.cast : ℤ → ZMod p) eq
  obtain ⟨⟨a,rfl⟩,⟨d,rfl⟩⟩ := strip ha hb bad eq0
  have eq1 : A*first p t d e f=B*first p t a b c := by
    apply mul_left_cancel₀ np
    unfold norm at eq
    unfold first
    linear_combination eq
  have eq2 : (A:ZMod p)*(e:ZMod p)^3=B*(b:ZMod p)^3 := by
    have h : (A:ZMod p)*(t*e^3:ZMod p)=B*(t*b^3:ZMod p) := by
      simpa [first] using congrArg (Int.cast : ℤ → ZMod p) eq1
    apply mul_left_cancel₀ ht
    linear_combination h
  obtain ⟨⟨b,rfl⟩,⟨e,rfl⟩⟩ := strip ha hb bad eq2
  have eq3 : A*second p t d e f=B*second p t a b c := by
    apply mul_left_cancel₀ np
    unfold first at eq1
    unfold second
    linear_combination eq1
  have eq4 : (A:ZMod p)*(f:ZMod p)^3=B*(c:ZMod p)^3 := by
    have h : (A:ZMod p)*(t^2*f^3:ZMod p)=B*(t^2*c^3:ZMod p) := by
      simpa [second] using congrArg (Int.cast : ℤ → ZMod p) eq3
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    linear_combination h
  obtain ⟨hc,hf⟩ := strip ha hb bad eq4
  exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,hc,dvd_mul_right _ _,dvd_mul_right _ _,hf⟩

theorem match_integral {A B t : ℤ} (ha : (A:ZMod p)≠0) (hb : (B:ZMod p)≠0)
    (ht : (t:ZMod p)≠0) {a b c d e f : ℤ} (nz : norm ((p:ℤ)*t) a b c ≠ 0)
    (eq : A*norm ((p:ℤ)*t) d e f=B*norm ((p:ℤ)*t) a b c) : Match (A:ZMod p) B := by
  induction k : (norm ((p:ℤ)*t) a b c).natAbs using Nat.strong_induction_on
    generalizing a b c d e f with
  | h k ih =>
    by_contra bad
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩,⟨e,rfl⟩,⟨f,rfl⟩⟩ :=
      strip_all ha hb ht bad eq
    have sc (x y z : ℤ) : norm ((p:ℤ)*t) (p*x) (p*y) (p*z) =
         (p:ℤ)^3*norm ((p:ℤ)*t) x y z := by unfold norm;ring
    rw [sc] at nz
    rw [sc,sc] at eq
    rw [sc,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at k
    obtain ⟨pn,v⟩ := mul_ne_zero_iff.mp nz
    have pp : 1<p^3 := one_lt_pow₀ hp.out.one_lt (by decide)
    have lt := lt_mul_of_one_lt_left (Int.natAbs_pos.mpr v) pp
    apply bad
    refine ih _ (lt.trans_eq k) (d:=d) (e:=e) (f:=f) v ?_ rfl
    apply mul_left_cancel₀ pn
    linear_combination eq

theorem Shares.residue {n A B : ℤ} (s : Shares n A B)
    (ha : (A:ZMod p)≠0) (hb : (B:ZMod p)≠0)
    (hn : (p:ℤ) ∣ n) (h2 : ¬(p:ℤ)^2 ∣ n) : Match (A:ZMod p) B := by
  obtain ⟨t,rfl⟩ := hn
  have ht : (t:ZMod p)≠0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    apply h2
    rw [sq]
    exact mul_dvd_mul (dvd_refl _) h
  obtain ⟨a,b,c,d,e,f,nz,eq⟩ := s.clear (by intro h;simp [h] at ha)
  exact match_integral ha hb ht nz eq

#print axioms match_integral
#print axioms Shares.residue
end ThreeCubesResearch.ICN.Section
