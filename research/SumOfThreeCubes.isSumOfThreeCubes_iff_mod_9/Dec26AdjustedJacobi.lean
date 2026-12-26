import Dec26AdjustedLocal

/-! The adjusted local quantities for a primary Jacobi generator multiply
to one, including its own prime and every prime in the coefficient. -/

namespace ThreeCubesResearch.AdjustedCubic
open EisensteinResidual QuadraticAlgebra CubicJacobi PrimeImage CubicFrobenius
open CubicLocal Finset

def Covers (S : Finset ℕ) (n : ℕ) := n.primeFactors ⊆ S

def Law (S : Finset ℕ) (m : ℕ) (C : Eis) :=
  ∃ u : ℕ → Eis, (∀ q ∈ S, Rule m q C (u q)) ∧ ∏ q ∈ S, u q = 1

variable {S : Finset ℕ} {C D : Eis} {m n p : ℕ}

lemma Covers.prod (hm : m≠0) (hs : Covers S m) :
    ∏ q ∈ S, q^(m.factorization q) = m := by
  exact (Finset.prod_subset (f := fun q => q^(m.factorization q)) hs (by
    intro q _ hq
    have h : m.factorization q=0 := Finsupp.notMem_support_iff.mp (by
      rwa [Nat.support_factorization])
    rw [h,pow_zero])).symm.trans (Nat.prod_factorization_pow_eq_self hm)

lemma Covers.complement (hm : m≠0) (hs : Covers S m) (hp : p∈S) :
    ∏ q ∈ S.erase p, q^(m.factorization q) = ordCompl[p] m := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.ordProj_pos m p)
  rw [Finset.prod_erase_mul _ _ hp,hs.prod hm,mul_comm (ordCompl[p] m),
    Nat.ordProj_mul_ordCompl_eq_self]

lemma Law.mul (hs : ∀ q∈S, Nat.Prime q) (nc : N C≠0) (nd : N D≠0)
    (a : Law S m C) (b : Law S m D) : Law S m (C*D) := by
  obtain ⟨u,hu,eu⟩ := a
  obtain ⟨v,hv,ev⟩ := b
  exact ⟨fun q => u q * v q,fun q hq => Rule.mul (hs q hq) nc nd (hu q hq) (hv q hq),
    by rw [Finset.prod_mul_distrib,eu,ev,one_mul]⟩

lemma Law.conj (a : Law S m C) : Law S m (star C) := by
  obtain ⟨u,hu,eu⟩ := a
  exact ⟨fun q => star (u q),fun q hq => (hu q hq).conj,
    by rw [←star_prod,eu,star_one]⟩

variable [hp : Fact p.Prime] {χ : MulChar (ZMod p) Eis}

lemma jacobi_norm (ho : orderOf χ=3) : N (jacobiSum χ χ)=p := by
  rw [N,norm_sum ho,Int.natAbs_natCast]

lemma self_rule (hm : m≠0) (sp : p%3=1) (ho : orderOf χ=3) :
    Rule m p (jacobiSum χ χ) ((χ ((ordCompl[p] m:ℕ):ZMod p))^2) := by
  let a : ZMod p := ((ordCompl[p] m:ℕ):ZMod p)
  have ha : a≠0 := by
    rw [show a=((ordCompl[p] m:ℕ):ZMod p) from rfl, Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_ordCompl hp.out hm
  refine ⟨?_,?_⟩
  · rw [←pow_mul,mul_comm,pow_mul,char_cube ho ha,one_pow]
  rw [if_pos ((jacobi_norm ho).symm ▸ dvd_refl p)]
  refine ⟨sp,?_⟩
  intro f nf
  have hc := congrArg f (char_cube ho ha)
  rw [map_pow,map_one] at hc
  have e : (f (χ a))^2 = a^((p-1)/3) := by
    apply mul_left_cancel₀ (show f (χ a)≠0 from fun h => by
      rw [h,zero_pow (by decide : (3:ℕ)≠0)] at hc; exact zero_ne_one hc)
    rw [←pow_succ',hc,jacobi_inverse sp ho f nf ha]
  have hp1 : (ordCompl[p] p:ℕ)=1 := by simpa using Nat.ordCompl_self_pow (k:=1) hp.out
  rw [jacobi_norm ho,hp1,Nat.cast_one,one_mul,hp.out.factorization,
    Finsupp.single_eq_same,mul_one,pow_mul,jacobi_at_self sp ho f nf,one_pow,mul_one,map_pow]
  exact e

theorem jacobi_law (hs : ∀ q∈S, Nat.Prime q) (hm : m≠0) (cover : Covers S m)
    (mem : p∈S) (sp : p%3=1) (ho : orderOf χ=3) : Law S m (jacobiSum χ χ) := by
  let a : ZMod p := ((ordCompl[p] m:ℕ):ZMod p)
  let u := fun q : ℕ => if q=p then χ a ^ 2 else χ q ^ (m.factorization q)
  refine ⟨u,?_,?_⟩
  · intro q hq
    by_cases e : q=p
    · subst q
      simpa only [u,if_true,a] using self_rule hm sp ho
    rw [show u q=χ q ^ (m.factorization q) from if_neg e]
    apply regular_rule _ (CubicLocal.jacobi sp (hs q hq) (Ne.symm e) ho)
    rwa [jacobi_norm ho, Nat.prime_dvd_prime_iff_eq (hs q hq) hp.out]
  have eq : ∏ q ∈ S.erase p, u q=χ a := by
    calc
      _ = ∏ q ∈ S.erase p, χ ((q^(m.factorization q) : ℕ):ZMod p) := by
        refine Finset.prod_congr rfl ?_
        intro q hq
        rw [show u q=χ q ^ (m.factorization q) from if_neg (mem_erase.mp hq).1,
          Nat.cast_pow,map_pow]
      _ = χ a := by rw [←map_prod,←Nat.cast_prod,cover.complement hm mem]
  have na : a≠0 := by
    rw [show a=((ordCompl[p] m:ℕ):ZMod p) from rfl,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_ordCompl hp.out hm
  rw [←Finset.prod_erase_mul S u mem,eq,show u p=χ a^2 from if_pos rfl,←pow_succ']
  exact char_cube ho na

#print axioms jacobi_law
end ThreeCubesResearch.AdjustedCubic
