import Dec30CBReflectDescent

/-! Every nonzero integral A/D excludes a progression of prime divisors of the level. -/

noncomputable section
namespace ThreeCubesResearch.Bridge.Reflect

open NX.Toric
open scoped Classical

set_option maxHeartbeats 2500000

section Off

def Off (D : ℤ) : Prop := ∃ q : ℕ, ∃ _ : NeZero q, ∃ a : ZMod q, IsUnit a ∧
  ∀ p : ℕ, p.Prime → (p:ZMod q)=a → ¬IsSquare (D:ZMod p)

theorem Off.times {D : ℤ} (h : Off D) {v : ℕ} (l : 0<v) : Off ((v:ℤ)^2*D) := by
  obtain ⟨q,i,a,u,t⟩ := h
  have q0 := NeZero.pos q
  have j : NeZero (q*v) := ⟨by positivity⟩
  let z := dvd_mul_right q v
  obtain ⟨b,e⟩ := ZMod.unitsMap_surjective z u.unit
  refine ⟨q*v,j,b,b.isUnit,?_⟩
  intro p h r H
  have : Fact p.Prime := ⟨h⟩
  have f : (p:ZMod q)=a := by
    have x := congrArg Units.val e
    change ZMod.castHom z (ZMod q) (b:ZMod (q*v))=a at x
    rwa [←r,map_natCast] at x
  have l : p.Coprime (q*v) := (ZMod.isUnit_iff_coprime _ _).mp (by rw [r];exact b.isUnit)
  have n : (v:ZMod p)≠0 := fun c => (h.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp l).2)
    ((ZMod.natCast_eq_zero_iff v p).mp c)
  apply t p h f
  push_cast at H
  obtain ⟨d,y⟩ := H
  refine ⟨d/v,?_⟩
  rw [←sq,div_pow,eq_div_iff (pow_ne_zero _ n),mul_comm,sq d,y]

theorem odd_off {r s : ℕ} (h : r.Prime) (i : r≠2) (j : 0<s) (v : r.Coprime s) :
    Off ((r:ℤ)*s) := by
  have : Fact r.Prime := ⟨h⟩
  obtain ⟨z,t⟩ := FiniteField.exists_nonsquare (F:=ZMod r)
    (by rw [ZMod.ringChar_zmod_n];exact i)
  have z0 : z≠0 := by rintro rfl;exact t ⟨0,by simp⟩
  have c : r.Coprime (4*s) := ((h.coprime_iff_not_dvd.mpr
    (fun q => i ((Nat.prime_dvd_prime_iff_eq h Nat.prime_two).mp
      (h.dvd_of_dvd_pow (by simpa using q : r∣2^2)))))).mul_right v
  obtain ⟨a,f,g⟩ := Nat.chineseRemainder c z.val 1
  have R : (a:ZMod r)=z := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr f,ZMod.natCast_zmod_val]
  have b : a.Coprime r := (h.coprime_iff_not_dvd.mpr
    (fun y => z0 (R.symm.trans ((ZMod.natCast_eq_zero_iff a r).mpr y)))).symm
  have l : a.Coprime (4*s) := Nat.coprime_of_mul_modEq_one 1 (by simpa using g)
  have r0 := h.pos
  refine ⟨r*(4*s),⟨by positivity⟩,a,(ZMod.isUnit_iff_coprime _ _).mpr (b.mul_right l),?_⟩
  intro p hp e
  have : Fact p.Prime := ⟨hp⟩
  have y := (ZMod.natCast_eq_natCast_iff _ _ _).mp e
  have w : (p:ZMod r)=z := ((ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (y.of_dvd (dvd_mul_right _ _))).trans R
  have o : p≡1 [MOD 4*s] := (y.of_dvd (dvd_mul_left _ _)).trans g
  have p4 : p%4=1 := o.of_dvd (dvd_mul_right _ _)
  have j : p%(4*s)=1 := by rw [Nat.ModEq] at o;rw [o,Nat.mod_eq_of_lt (by omega : 1<4*s)]
  have A : legendreSym r p= -1 := by
    rw [legendreSym.eq_neg_one_iff,Int.cast_natCast,w]
    exact t
  have B : legendreSym p s=1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym,jacobiSym.mod_right _
      (hp.odd_of_ne_two (by omega)),Int.natAbs_natCast,j,jacobiSym.one_right]
  rw [←legendreSym.eq_neg_one_iff,legendreSym.mul,B,mul_one,
    ←legendreSym.quadratic_reciprocity_one_mod_four p4 i,A]

theorem two_off : Off 2 := by
  refine ⟨8,inferInstance,5,by decide,?_⟩
  intro p hp e
  have : Fact p.Prime := ⟨hp⟩
  have t : p%8=5 := (ZMod.natCast_eq_natCast_iff p 5 8).mp (by simpa using e)
  rw [←legendreSym.eq_neg_one_iff,legendreSym.at_two (by omega),ZMod.χ₈_nat_mod_eight,t]
  decide

theorem pos_off {m : ℕ} (hm : 0< m) (h : ∀ t : ℕ, t^2≠m) : Off m := by
  obtain ⟨u,v,g,l,y,n⟩ := Nat.sq_mul_squarefree_of_pos hm
  rw [←y,Nat.cast_mul,Nat.cast_pow]
  apply Off.times _ l
  have non : u≠1 := by intro e;exact h v (by rw [←y,e,mul_one])
  by_cases f : u=2
  · rw [f,Nat.cast_ofNat];exact two_off
  have a : ∃ r s : ℕ, r.Prime ∧ r≠2 ∧ u=r*s := by
    obtain ⟨r,b,s,e⟩ := Nat.exists_prime_and_dvd non
    by_cases q : r=2
    · subst r
      have s1 : s≠1 := by intro j;rw [j,mul_one] at e;exact f e
      obtain ⟨r,i,v,b⟩ := Nat.exists_prime_and_dvd s1
      have cop : (2:ℕ).Coprime s := Nat.coprime_of_squarefree_mul (by rwa [←e])
      have p : r≠2 := by intro z;subst r;exact (Nat.prime_two.coprime_iff_not_dvd.mp cop) ⟨v,b⟩
      exact ⟨r,2*v,i,p,by rw [e,b];ring⟩
    exact ⟨r,s,b,q,e⟩
  obtain ⟨r,s,i,q,e⟩ := a
  rw [e,Nat.cast_mul]
  exact odd_off i q (by by_contra! k;rw [Nat.eq_zero_of_le_zero k,mul_zero] at e;omega)
    (Nat.coprime_of_squarefree_mul (by rwa [←e]))

#print axioms pos_off

end Off

section Inert

variable {k A B C : ℤ} {p n : ℕ}

theorem discr_off (i : k≠0) : Off (k^3*(k^3-4)) := by
  by_cases l : k=1
  · rw [l,show (1:ℤ)^3*(1^3-4)= -3 by decide]
    refine ⟨12,inferInstance,5,by decide,?_⟩
    intro p hp e
    have : Fact p.Prime := ⟨hp⟩
    have t : p%12=5 := (ZMod.natCast_eq_natCast_iff p 5 12).mp (by simpa using e)
    rw [←legendreSym.eq_neg_one_iff,jacobiSym.legendreSym.to_jacobiSym,
      jacobiSym.mod_right _ (hp.odd_of_ne_two (by omega)),show 4*(-3:ℤ).natAbs=12 by decide,t]
    norm_num
  let z := |k^3-2|
  have e : 3≤z := by
    rcases (show k≤ -1 ∨ 2≤k by omega) with h|h
    · have f := mul_le_mul_of_nonpos_right (show (1:ℤ)≤k^2 by nlinarith) (by omega : k≤0)
      unfold z
      exact (show 3≤ -(k^3-2) by nlinarith).trans (neg_le_abs _)
    have f := pow_le_pow_left₀ (by decide : (0:ℤ)≤2) h 3
    unfold z
    exact (show 3≤ k^3-2 by linarith).trans (le_abs_self _)
  have f : k^3*(k^3-4)=z^2-4 := by unfold z;rw [sq_abs];ring
  have t : 0<z^2-4 := by nlinarith
  rw [f,←Int.natAbs_of_nonneg t.le]
  apply pos_off (Int.natAbs_pos.mpr t.ne')
  intro v h
  have u : (v:ℤ)^2=z^2-4 := by rw [←Int.natAbs_of_nonneg t.le]; exact_mod_cast h
  have q : (v:ℤ)<z := by nlinarith
  have r : (v:ℤ)+1≤z := by omega
  nlinarith

theorem Entry.split [Fact p.Prime] (g : Entry (n:ℤ) k A B C) (l : p∣n) :
    IsSquare ((k^3*(k^3-4):ℤ):ZMod p) := by
  have lev := congrArg (Int.cast (R:=ZMod p)) g.level
  have con := congrArg (Int.cast (R:=ZMod p)) g.conic
  obtain ⟨u,v,e⟩ := g.unit
  have z := congrArg (Int.cast (R:=ZMod p)) e
  push_cast at lev con z
  rw [(ZMod.natCast_eq_zero_iff n p).mpr l] at lev z
  have bn : (B:ZMod p)≠0 := by intro T;simp [T] at z
  refine ⟨(2*(C:ZMod p)+(2-(k:ZMod p)^3)*B)/B,?_⟩
  push_cast
  rw [←sq,div_pow,eq_div_iff (pow_ne_zero _ bn)]
  linear_combination -4*con+4*((A:ZMod p)-B-C)*lev

theorem excluded (i : k≠0) : ∃ q : ℕ, ∃ _ : NeZero q, ∃ a : ZMod q, IsUnit a ∧
    ∀ p : ℕ, p.Prime → (p:ZMod q)=a →
    ∀ {n : ℕ} {A B C : ℤ}, Entry (n:ℤ) k A B C → ¬p∣n := by
  obtain ⟨q,j,a,u,h⟩ := discr_off i
  refine ⟨q,j,a,u,?_⟩
  intro p hp e n A B C g l
  have : Fact p.Prime := ⟨hp⟩
  exact h p hp e (g.split l)

#print axioms excluded

end Inert

end ThreeCubesResearch.Bridge.Reflect
end
