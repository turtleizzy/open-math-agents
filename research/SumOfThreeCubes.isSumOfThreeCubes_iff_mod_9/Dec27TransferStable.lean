import Dec27TransferPrimitiveNorm
import Dec27TransferMark
import Mathlib.Data.Nat.Factorization.Induction

/-! Primitive representatives at every threshold for the surviving residue classes. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P M Q : ℕ} {b : ℤ} {A B : Eis}

def tag (M : ℕ) (A : Eis) : ZMod M × ZMod M := (A.re,A.im)

theorem same {M : ℕ} (h : tag M A=tag M B) : Rel M A B :=
  ⟨(ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst h),
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.snd h)⟩

def Abundant (b : ℤ) (M : ℕ) (A : Eis) :=
  ∀ Q : ℕ, ∃ V : Eis, Good b Q V.norm ∧ Primitive V ∧ Rel M V A

theorem Abundant.mul (ha : Abundant b M A) (hb : Abundant b M B) :
    Abundant b M (A*B) := by
  intro L
  obtain ⟨V,hv,pv,ev⟩ := ha L
  obtain ⟨U,hu,pu,eu⟩ := hb (max L V.norm.natAbs)
  exact ⟨V*U,by rw [map_mul];exact hv.mul (hu.weaken (le_max_left ..)),
    pv.mul pu (hu.separate hv.pos.ne' (le_max_right ..)),ev.mul eu⟩

theorem stable_primitive (r : Range b P M) :
    ∃ Q : ℕ, P≤Q ∧ ∀ A : Eis, Good b Q A.norm → Primitive A → Abundant b M A := by
  classical
  have : NeZero M := ⟨r.pos.ne'⟩
  let R (t : ZMod M × ZMod M) (n : ℕ) :=
    ∃ V : Eis, Good b n V.norm ∧ Primitive V ∧ tag M V=t
  have bd (t : ZMod M × ZMod M) : ∃ n, R t n → ∀ k, R t k := by
    by_cases h : ∀ k, R t k
    · exact ⟨0,fun _ => h⟩
    push Not at h
    obtain ⟨n,hn⟩ := h
    exact ⟨n,fun a => (hn a).elim⟩
  choose n hn using bd
  obtain ⟨L,hL⟩ := Finite.bddAbove_range n
  refine ⟨max P L,le_max_left _ _,?_⟩
  intro A ha pa k
  have le : n (tag M A)≤max P L := (hL ⟨tag M A,rfl⟩).trans (le_max_right _ _)
  obtain ⟨V,hv,pv,e⟩ := hn (tag M A) ⟨A,ha.weaken le,pa,rfl⟩ k
  exact ⟨V,hv,pv,same e⟩

theorem stable_all_aux
    (h : ∀ A : Eis, Good b Q A.norm → Primitive A → Abundant b M A) :
    ∀ n : ℕ, ∀ C : Eis, C.norm=n → Good b Q C.norm → Abundant b M C := by
  refine induction_on_primes (motive:=fun n => ∀ C : Eis, C.norm=n →
    Good b Q C.norm → Abundant b M C) ?_ ?_ ?_
  · intro C e g
    have := g.pos
    omega
  · intro C e g
    exact h C g (primitive_unit (by simpa using e))
  intro p a hp ih C e g
  rw [Int.natCast_mul] at e
  have dp : (p:ℤ)∣C.norm := ⟨a,e⟩
  have pp : 0<(p:ℤ) := by exact_mod_cast hp.pos
  obtain ⟨V,W,hc,hv,pv⟩ := prime_part g hp dp
  have hw : W.norm=(a:ℤ) := by
    rw [hc,map_mul,hv] at e
    exact mul_left_cancel₀ pp.ne' e
  have gv : Good b Q V.norm := by rw [hv];exact g.of_dvd pp dp
  have gw := g.quotient pp (show C.norm=(p:ℤ)*W.norm by rw [hw];exact e)
  rw [hc]
  exact (h V gv pv).mul (ih W hw gw)

theorem stable (r : Range b P M) :
    ∃ Q : ℕ, P≤Q ∧ ∀ A : Eis, Good b Q A.norm → Abundant b M A := by
  obtain ⟨Q,le,h⟩ := stable_primitive r
  refine ⟨Q,le,?_⟩
  intro A ha
  exact stable_all_aux h A.norm.natAbs A (Int.natAbs_of_nonneg ha.pos.le).symm ha

#print axioms stable

end ThreeCubesResearch.ResidualTransfer
