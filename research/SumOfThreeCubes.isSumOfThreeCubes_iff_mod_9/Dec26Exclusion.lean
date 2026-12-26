import Dec26Detect

/-! A nontrivial choice at one prime and trivial choices everywhere
else cannot occur on the rational surface if the exponent of that
prime in the level is not divisible by three. -/
namespace ThreeCubesResearch.CubicPatch
open EisensteinResidual QuadraticAlgebra CubicPower CubicLocal TripleReciprocity

def AtThree (n : ℤ) (p : ℕ) (a b : ℤ) : Prop :=
  ¬3∣a ∧ 3∣axis n a b ∧ (9∣axis n a b ↔ p≠3)

def AtPrime (n : ℤ) (p q : ℕ) (a b : ZMod q) : Prop :=
  a^2-a*b+b^2≠0 ∧
    if q=p then Detect q (mode n) a b
    else if Hard n then a+b=0 else b=0

def Patch (n : ℤ) (p : ℕ) (a b : ℤ) : Prop :=
  AtThree n p a b ∧ ∀ q∈n.natAbs.primeFactors, q≠3 → AtPrime n p q a b

variable {n a b z t : ℤ} {p q : ℕ}

lemma AtThree.norm (h : AtThree n p a b) : ¬3∣(frame n a b).norm := by
  obtain ⟨ha,hb,_⟩ := h
  unfold frame
  unfold axis at hb
  split_ifs at hb ⊢
  · exact norm_three (by omega)
  · exact unit_plain ha hb

lemma Patch.coprime (hn : n≠0) (h : Patch n p a b) : IsCoprime n (frame n a b).norm := by
  apply Int.isCoprime_iff_nat_coprime.mpr
  apply Nat.coprime_of_dvd
  intro q hq hd
  rw [←Int.natCast_dvd]
  by_cases he : q=3
  · subst q
    exact h.1.norm
  have ht := (h.2 q (Nat.mem_primeFactors.mpr ⟨hq,hd,Int.natAbs_ne_zero.mpr hn⟩) he).1
  intro dv
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dv
  rw [frame_norm] at hv
  push_cast at hv
  exact ht hv

lemma AtPrime.square (h : AtPrime n p q a b) (hne : q≠p) :
    (q:ℤ)∣(frame n a b*frame n a b).im := by
  have h0 := (if_neg hne).mp h.2
  unfold frame
  split_ifs at h0 ⊢
  · rw [square_factor]
    apply dvd_mul_of_dvd_left
    exact dvd_neg.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_add]; exact h0))
  · have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have e : (plain a b*plain a b).im=b*(2*a-b) := by simp [plain];ring
    rw [e]
    exact dvd_mul_of_dvd_left d _

lemma Patch.one_iff (h : Patch n p a b) (hq : q∈n.natAbs.primeFactors)
    (nh : ¬(q:ℤ)∣(frame n a b).norm)
    {A : Eis} (hv : Value q (frame n a b) A) : A=1 ↔ q≠p := by
  have hpq := Nat.prime_of_mem_primeFactors hq
  constructor
  · intro e he
    subst q
    by_cases h3 : p=3
    · subst p
      have h9 := (nine_iff h.1.norm hv).mpr e
      rw [frame_im] at h9
      exact h.1.2.2.mp h9 rfl
    have d := (if_pos rfl).mp (h.2 p hq h3).2
    exact d.ne_one hpq h3 nh hv e
  · intro he
    apply CubicLocal.trivial hpq nh _ _ hv
    · intro h3
      rw [frame_im]
      exact h.1.2.2.mpr (by omega)
    · exact fun ne => (h.2 q hq ne).square he

lemma single_prod {l : List ℕ} {f : ℕ → Eis}
    (h : ∀ q∈l, q≠p → f q=1) : (l.map f).prod=(f p)^(l.count p) := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons,List.prod_cons,ih (fun r hr => h r (List.mem_cons_of_mem q hr))]
    by_cases e : q=p
    · subst q
      rw [List.count_cons_self,pow_succ']
    · rw [List.count_cons_of_ne e,h q (by simp) e,one_mul]

theorem exclusion (hn : n≠0) (weight : ¬3∣n.natAbs.factorization p)
    (h : Patch n p a b) (ht : ¬3∣t) (eq : a^3+b^3+z^3=n*t^3) : False := by
  let l := n.natAbs.primeFactorsList
  have hl : ∀ q∈l, Nat.Prime q := fun _ h => Nat.prime_of_mem_primeFactorsList h
  have hm : (l.prod:ℤ)=n ∨ (l.prod:ℤ)= -n := by
    rw [show l.prod=n.natAbs from Nat.prod_primeFactorsList (Int.natAbs_ne_zero.mpr hn)]
    rcases Int.natAbs_eq n with e|e <;> omega
  have hc := h.coprime hn
  have hr := regular hl hm hc
  rw [frame_norm] at hc
  have hb : Balanced l (frame n a b) := by
    unfold frame
    split_ifs with hd
    · exact homogeneous hd ht eq hl hm hc
    · have ht' : t≠0 := fun e => ht (e.symm ▸ dvd_zero _)
      exact unrotated h.1.1 (by simpa [axis,hd] using h.1.2.1) ht' eq hl hm hc
  obtain ⟨f,hf,he⟩ := hb
  have v (q : ℕ) (hq : q∈l) : f q=1 ↔ q≠p :=
    h.one_iff (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq) (hr q hq).2 (hf q hq)
  rw [single_prod (p:=p) (fun q hq => (v q hq).mpr),Nat.primeFactorsList_count_eq] at he
  have mem : p∈l := List.count_pos_iff.mp (by
    rw [Nat.primeFactorsList_count_eq]
    exact Nat.pos_of_ne_zero (fun e => weight (e.symm ▸ dvd_zero _)))
  have h3 := orderOf_eq_prime (cube_one (hf p mem)) ((v p mem).not.mpr (not_not.mpr rfl))
  exact weight (h3 ▸ orderOf_dvd_of_pow_eq_one he)

#print axioms exclusion
end ThreeCubesResearch.CubicPatch
