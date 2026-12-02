import ResidualNormSieve
import ResidualNormCover

/-! If every prime dividing a primitive norm is represented by the principal
binary form of conductor L, its Eisenstein generator lies on one of the
three coordinate directions modulo L. -/

namespace ThreeCubesResearch.ResidualOrderSupport
open QuadraticAlgebra EisensteinResidual EisensteinCube InertResidualFactors

def Axis (L : ℕ) (d : Eis) : Prop := (L:ℤ)∣d.re ∨ (L:ℤ)∣d.im ∨ (L:ℤ)∣d.re-d.im

private theorem axis_unit (L : ℕ) {d : Eis} (u : IsUnit d) : Axis L d := by
  obtain ⟨u,rfl⟩ := u
  have H := unit_cases u
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at H
  rcases H with h|h|h|h|h|h <;> obtain ⟨a,b⟩ := h <;> simp [Axis,a,b]

private theorem axis_mul {L : ℕ} {d e : Eis} (a : Axis L d) (b : Axis L e) : Axis L (d*e) := by
  let test (a b : ZMod L) := a=0 ∨ b=0 ∨ a=b
  have reduce (a b : ℤ) : ((L:ℤ)∣a ∨ (L:ℤ)∣b ∨ (L:ℤ)∣a-b) ↔ test a b := by
    dsimp only [test]
    have zero (c : ℤ) : (L:ℤ)∣c ↔ (c:ZMod L)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c L).symm
    rw [zero a,zero b,zero (a-b),Int.cast_sub,sub_eq_zero]
  have table (j k l m : ZMod L) (a : test j k) (b : test l m) :
      test (j*l-k*m) (j*m+k*l-k*m) := by
    rcases a with h|h|h <;> rcases b with i|i|i <;> simp [test,h,i]
  have H := table _ _ _ _ ((reduce _ _).mp a) ((reduce _ _).mp b)
  apply (reduce _ _).mpr
  simpa [re_mul,im_mul,sub_eq_add_neg] using H

def PrincipalForm (L p : ℕ) : Prop := ∃ x y : ℤ, (p:ℤ)=x^2-x*(L*y)+(L*y)^2

private theorem remove {L p : ℕ} (hp : p.Prime) (form : PrincipalForm L p) {d : Eis}
    (dv : (p:ℤ)∣d.norm) : ∃ v e : Eis, d=v*e ∧ v.norm=p ∧ Axis L v := by
  obtain ⟨x,y,h⟩ := form
  let a : Eis := ⟨x,L*y⟩
  have norm : a.norm=p := by rw [norm_formula,h]
  have starNorm : (star a).norm=p := by simpa using norm
  have isprime := ResidualNormCover.prime_norm hp norm
  have prod : a*star a=(p:Eis) := by rw [←algebraMap_norm_eq_mul_star,norm];simp
  have pd : (p:Eis)∣d*star d := by
    rw [←algebraMap_norm_eq_mul_star]
    obtain ⟨k,eq⟩ := dv
    refine ⟨(k:Eis),?_⟩
    rw [eq];simp
  have divides := dvd_trans (show a∣(p:Eis) from ⟨star a,prod.symm⟩) pd
  have aA : Axis L a := Or.inr (Or.inl ⟨y,rfl⟩)
  have bA : Axis L (star a) := Or.inr (Or.inl ⟨-y,by change -((L:ℤ)*y)=(L:ℤ)*(-y);ring⟩)
  rcases isprime.dvd_mul.mp divides with pos|neg
  · obtain ⟨e,E⟩ := pos
    exact ⟨a,e,E,norm,aA⟩
  · obtain ⟨e,E⟩ := neg
    exact ⟨star a,star e,by simpa [mul_comm] using congrArg star E,starNorm,bA⟩

private theorem axis_of_norm {L : ℕ} (n : ℕ) (pos : 0<n)
    (form : ∀ p : ℕ, p.Prime → p∣n → PrincipalForm L p) (d : Eis) (H : d.norm=n) : Axis L d := by
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    by_cases one : n=1
    · apply axis_unit
      apply isUnit_iff_norm_isUnit.mpr
      simp [H,one]
    obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd one
    have pd : (p:ℤ)∣d.norm := H ▸ (by exact_mod_cast div)
    obtain ⟨v,e,eq,nv,axis⟩ := remove hp (form p hp div) pd
    have N : (n:ℤ)=p*e.norm := by rw [←H,eq,map_mul,nv]
    have nonneg := norm_nonneg e
    have cast := Int.toNat_of_nonneg nonneg
    have N' : n=p*e.norm.toNat := by exact_mod_cast (show (n:ℤ)=(p:ℤ)*(e.norm.toNat:ℤ) by rw [cast,N])
    have positive : 0<e.norm.toNat := by by_contra! z;simp [Nat.eq_zero_of_le_zero z] at N';omega
    have less : e.norm.toNat<n := by rw [N'];simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt positive
    have part : e.norm.toNat∣n := ⟨p,by rw [N',mul_comm]⟩
    rw [eq]
    exact axis_mul axis (ih _ less positive (fun q hq dq => form q hq (dvd_trans dq part)) e cast.symm)

theorem split_factor {L : ℕ} {d : Eis} (cop : IsCoprime d.re d.im) (pos : 0<d.norm)
    (re3 : d.re%3=1) (im3 : d.im%3=1) (off : ¬Axis L d) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ (p:ℤ)∣d.norm ∧ ¬PrincipalForm L p := by
  by_contra! missing
  apply off
  apply axis_of_norm (L:=L) d.norm.toNat (by omega) _ d (Int.toNat_of_nonneg pos.le).symm
  intro p hp dv
  have pd : (p:ℤ)∣d.norm := by exact_mod_cast (Int.toNat_of_nonneg pos.le) ▸ (show (p:ℤ)∣(d.norm.toNat:ℤ) by exact_mod_cast dv)
  have nd : d.norm=Q d.re d.im := by simp [norm_formula,Q]
  have two : p%3≠2 := by
    intro h
    exact (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mp (inert_coprime hp h cop) (nd ▸ pd)
  have mod3 (r : ℤ) (hr : r%3=1) : (r:ZMod 3)=1 :=
    (ZMod.intCast_eq_intCast_iff r 1 3).2 hr
  have calc3 : (d.norm:ZMod 3)=1 := by simp [norm_formula,mod3 _ re3,mod3 _ im3]
  have three : p≠3 := by
    rintro rfl
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd d.norm 3).2 pd
    simp [calc3] at zero
  have one : p%3=1 := by
    by_contra! bad
    have fd : 3∣p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hp).mp fd with a|a <;> omega
  exact missing p hp one pd

end ThreeCubesResearch.ResidualOrderSupport
