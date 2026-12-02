import HBMTranslatedAllIdealMoments

/-! Bounded norm divisors detecting the full ideal divisor count. This is
the arithmetic short-divisor input to Heath-Brown 2001 Lemmas 4.4–4.5. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedShortIdealDivisor
open NumberField Finset HBMTranslatedIdealCounting HBMTranslatedIdealRefinement
open scoped nonZeroDivisors
variable (K : Type*) [Field K] [NumberField K]

theorem prime_tau (P : NZ K) (prime : Prime P.val) : (divs K P).card≤2 := by
  classical
  have inc : divs K P⊆{1,P} := by
    intro I hi
    obtain h|h := prime.irreducible.dvd_iff.1 ((mem_divs K _ _).1 hi)
    · exact mem_insert.2 (Or.inl (Subtype.ext (by simpa [Ideal.one_eq_top] using Ideal.isUnit_iff.1 h)))
    · exact mem_insert.2 (Or.inr (mem_singleton.2 (Subtype.ext (associated_iff_eq.1 h).symm)))
  exact (card_le_card inc).trans (card_insert_le .. |>.trans (by simp))

private theorem prime_list (I : NZ K) :
    ∃ L : List (NZ K),L.prod=I ∧ ∀ P∈L,Prime P.val := by
  have existsL (I' : Ideal (𝓞 K)) : I'≠0 →
      ∃ L : List (NZ K),L.prod.val=I' ∧ ∀ P∈L,Prime P.val := by
    induction I' using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => intro n;exact (n rfl).elim
    | h₂ a unit => intro _;exact ⟨[],by simpa [Ideal.one_eq_top] using (Ideal.isUnit_iff.1 unit).symm,by simp⟩
    | h₃ a p ne prime ih =>
      intro _
      obtain ⟨L,e,all⟩ := ih ne
      let P : NZ K := ⟨p,mem_nonZeroDivisors_iff_ne_zero.2 prime.ne_zero⟩
      refine ⟨P::L,?_,?_⟩
      · change p*L.prod.val=p*a;rw [e]
      · intro q hq
        obtain rfl|h := List.mem_cons.1 hq
        · exact prime
        · exact all q h
  obtain ⟨L,e,h⟩ := existsL I.val (nonZeroDivisors.coe_ne_zero I)
  exact ⟨L,Subtype.ext e,h⟩

/-- A factor of norm above T is either short (norm at most T²) or a single
prime. The complementary ideal exactly divides the source ideal. -/
theorem chunk {T : ℕ} (tp : 0<T) (I : NZ K) (big : T<norm K I) :
    ∃ U D : NZ K,I=U*D ∧ T<norm K U ∧ (norm K U≤T^2 ∨ (divs K U).card≤2) := by
  obtain ⟨L,eq,all⟩ := prime_list K I
  subst I
  induction L with
  | nil =>
    have one : norm K ((1 : NZ K))=1 := map_one Ideal.absNorm
    simp only [List.prod_nil,one] at big;omega
  | cons p L ih =>
    have all' (a) (h : a∈L) := all a (List.mem_cons_of_mem _ h)
    by_cases b : T<norm K L.prod
    · obtain ⟨U,D,e,hi,h⟩ := ih all' b
      exact ⟨U,p*D,by rw [List.prod_cons,e];ac_rfl,hi,h⟩
    by_cases pbig : T<norm K p
    · exact ⟨p,L.prod,rfl,pbig,Or.inr (prime_tau K p (all p (List.mem_cons_self)))⟩
    · refine ⟨(p::L).prod,1,(mul_one _).symm,big,Or.inl ?_⟩
      rw [List.prod_cons,HBMTranslatedIdealRefinement.norm_mul,sq]
      exact Nat.mul_le_mul (Nat.le_of_not_gt pbig) (Nat.le_of_not_gt b)

theorem bound {T B : ℕ} (tp : 0<T) (bp : 2≤B) (k : ℕ) (I : NZ K)
    (size : norm K I≤T^k) (short : ∀ A : NZ K,A.val∣I.val → norm K A≤T^2 → (divs K A).card≤B) :
    (divs K I).card≤B^(k+1) := by
  have tsmall : T≤T^2 := le_self_pow₀ tp (by decide)
  induction k generalizing I with
  | zero =>
    apply (short I (dvd_refl _) ?_).trans_eq (pow_one _).symm
    simp at size;omega
  | succ k ih =>
    by_cases already : norm K I≤T^2
    · apply (short I (dvd_refl _) already).trans
      exact le_self_pow₀ (by omega) (by omega)
    have high : T<norm K I := by omega
    obtain ⟨U,D,e,hi,sm⟩ := chunk K tp I high
    have uB : (divs K U).card≤B := sm.elim (fun a => short U (e ▸ dvd_mul_right ..) a) (fun a => a.trans bp)
    have ds : norm K D≤T^k := by
      rw [e,HBMTranslatedIdealRefinement.norm_mul,pow_succ,Nat.mul_comm (T^k)] at size
      exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hi.le).trans size) tp
    have din := ih D ds (fun A ad sm => short A (ad.trans (e ▸ dvd_mul_left ..)) sm)
    rw [e,pow_succ B (k+1),Nat.mul_comm (B^(k+1))]
    exact (HBMTranslatedAllIdealMoments.tau_mul K U D).trans (Nat.mul_le_mul uB din)

/-- Workable positive version of the maximum bound, in the form needed
when interchanging the cube and short-ideal sums. -/
theorem short_sum {T : ℕ} (tp : 0<T) (k : ℕ) (I : NZ K) (size : norm K I≤T^k) :
    (divs K I).card^2≤4^(k+1) * ∑ A ∈ (divs K I).filter (fun A => norm K A≤T^2),
      (divs K A).card^(2*(k+1)) := by
  classical
  let U := (divs K I).filter fun A => norm K A≤T^2
  have n1 : norm K (1 : NZ K)=1 := map_one Ideal.absNorm
  have in1 : 1∈U := mem_filter.2 ⟨(mem_divs K I 1).2 (one_dvd _),n1 ▸ Nat.one_le_pow _ _ tp⟩
  obtain ⟨A,hA,eq⟩ := exists_mem_eq_sup U ⟨1,in1⟩ (fun B => (divs K B).card)
  let H := (divs K A).card
  have hp : 0<H := card_pos.2 ⟨A,(mem_divs K A A).2 (dvd_refl _)⟩
  have tauBound := bound K tp (show 2≤2*H by omega) k I size (by
    intro Z zd zn
    have cmp := le_sup (f:=fun B : NZ K => (divs K B).card)
      (show Z∈U from mem_filter.2 ⟨(mem_divs K I Z).2 zd,zn⟩)
    rw [eq] at cmp
    change (divs K Z).card≤2*H;change (divs K Z).card≤H at cmp;omega)
  have h := Nat.pow_le_pow_left tauBound 2
  have use1 : H^(2*(k+1))≤∑ B ∈ U,(divs K B).card^(2*(k+1)) := single_le_sum (f:=fun B => (divs K B).card^(2*(k+1))) (fun _ _ => Nat.zero_le _) hA
  apply h.trans
  rw [←pow_mul,show (k+1)*2=2*(k+1) by omega,mul_pow,pow_mul 2 2 (k+1)]
  exact Nat.mul_le_mul_left _ use1

#print axioms short_sum
#print axioms bound
end ThreeCubesResearch.HBMTranslatedShortIdealDivisor
