import SquarefreeCubicParameters
import HBMTranslatedFixedDivisor
import CubicCancellation

/-! For an exact slope modulo a fixed integer, divide the pullback of a binary cubic by
that integer. A unit derivative at the slope allows the remaining prime to take
any unit residue modulo the prescribed factor. The translated prime-values theorem
is an explicit analytic input. -/
namespace ThreeCubesResearch.PrescribedPrimeFactorChart
open PrimeDenominatorForms PrimeDenominatorClasses SquarefreeCubicParameters

def slopeDerivative (a b c r : ℤ) := 3*a*r^2+2*b*r+c

theorem normalized {a b c d r Q h : ℤ} (eqn : form a b c d r 1=Q*h) (s t : ℤ) :
    form a b c d (Q*s+r*t) t =
      Q*form (a*Q^2) ((3*a*r+b)*Q) (slopeDerivative a b c r) h s t := by
  dsimp [form,slopeDerivative] at *
  linear_combination t^3*eqn

private theorem translated_unit (pv : TranslatedPrimeValues) {a b c d : ℤ}
    (ha : a≠0) (hc : IsCoprime a d) (irr : Irreducible (polynomial a b c d))
    (Q : ℕ) (pos : 0<Q) (s t : ℤ) (good : IsCoprime (Q:ℤ) (form a b c d s t))
    (L : ℕ) : ∃ (p : ℕ) (x y : ℤ), p.Prime ∧ L<p ∧
      form a b c d (s+Q*x) (t+Q*y)=p := by
  apply pv a b c d ha hc irr Q s t pos.ne' _ L
  intro p hp
  by_contra! fix
  have all := (HBMTranslatedFixedDivisor.local_fixed_iff hp).mp fix
  have hpZ : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  by_cases pQ : p∣Q
  · rw [if_pos pQ] at all
    exact hpZ.not_isUnit (good.isUnit_of_dvd' (by exact_mod_cast pQ) all)
  · rw [if_neg pQ] at all
    exact hpZ.not_isUnit (hc.isUnit_of_dvd' (by simpa [form] using all 1 0)
      (by simpa [form] using all 0 1))

theorem prescribed_prime (pv : TranslatedPrimeValues) {a b c d r h : ℤ} (ha : a≠0)
    (irr : Irreducible (polynomial a b c d)) (Q : ℕ) (pos : 0<Q)
    (eqn : form a b c d r 1=(Q:ℤ)*h)
    (endpoints : IsCoprime (a*(Q:ℤ)^2) h)
    (deriv : IsCoprime (slopeDerivative a b c r) (Q:ℤ))
    (w : ℤ) (unit : IsCoprime (Q:ℤ) w) (L : ℕ) :
    ∃ (p : ℕ) (u v : ℤ), p.Prime ∧ L<p ∧ (p:ZMod Q)=w ∧
      (u:ZMod Q)=r ∧ (v:ZMod Q)=1 ∧ IsCoprime u v ∧ form a b c d u v=Q*p := by
  let D := slopeDerivative a b c r
  let A := a*(Q:ℤ)^2
  let B := (3*a*r+b)*Q
  have qnz : (Q:ℤ)≠0 := by exact_mod_cast pos.ne'
  have an : A≠0 := mul_ne_zero ha (pow_ne_zero _ qnz)
  have hI : Irreducible (polynomial A B D h) := by
    apply irred_of_nonzero an
    intro x y hy zero
    apply integer_value_ne_zero ha irr ((Q:ℤ)*x+r*y) y hy
    rw [normalized eqn]; simpa [A,B,D] using congrArg (fun k : ℤ => (Q:ℤ)*k) zero
  obtain ⟨j,k,bz⟩ := deriv
  let s := j*(w-h)
  have smod : ((form A B D h s 1:ℤ):ZMod Q)=w := by
    have eq := congrArg (Int.castRingHom (ZMod Q)) bz
    simp at eq
    simp [A,B,D,s,form]
    linear_combination ((w:ZMod Q)-h)*eq
  have good : IsCoprime (Q:ℤ) (form A B D h s 1) := by
    apply (ZMod.coe_int_isUnit_iff_isCoprime ..).mp
    rw [smod]
    exact (ZMod.coe_int_isUnit_iff_isCoprime ..).mpr unit
  obtain ⟨p,x,y,prime,large,val⟩ := translated_unit pv an endpoints hI Q pos s 1 good L
  let S := s+(Q:ℤ)*x
  let T := 1+(Q:ℤ)*y
  let U := (Q:ℤ)*S+r*T
  have pp : form A B D h S T = p := val
  have cop := CubicCancellation.prime_parameters prime pp
  have cT : IsCoprime (Q:ℤ) T := ⟨-y,1,by dsimp [T]; ring⟩
  obtain ⟨i₁,i₂,iq⟩ := cT.mul_left cop
  have uv : IsCoprime U T := ⟨i₁,i₂-i₁*r,by dsimp [U]; linear_combination iq⟩
  have pmod := congrArg (Int.castRingHom (ZMod Q)) val
  have pclass : (p:ZMod Q)=w := by
    simpa [form] using pmod.symm.trans (by simpa [form] using smod)
  refine ⟨p,U,T,prime,large,pclass,by simp [U,T],by simp [T],uv,?_⟩
  rw [show form a b c d U T=(Q:ℤ)*form A B D h S T from normalized eqn S T,pp]

/-- Prepare an arbitrary simple affine residue root while keeping its residue and
making both endpoints of the divided form coprime. -/
theorem prepare {a b c d r : ℤ} (Q : ℕ) (cop : IsCoprime a d)
    (lead : IsCoprime (Q:ℤ) a) (root : (Q:ℤ)∣form a b c d r 1)
    (simple : IsCoprime (slopeDerivative a b c r) (Q:ℤ)) :
    ∃ r' h' : ℤ, (r':ZMod Q)=r ∧ form a b c d r' 1=(Q:ℤ)*h' ∧
      IsCoprime (a*(Q:ℤ)^2) h' ∧ IsCoprime (slopeDerivative a b c r') (Q:ℤ) := by
  obtain ⟨h,he⟩ := root
  obtain ⟨m,l,bez⟩ := lead
  obtain ⟨i,k,ds⟩ := simple
  let j₀ := i*(1-h)
  let j := l*a*j₀-m^2*(Q:ℤ)*r
  let r' := (Q:ℤ)*j+r
  let D := slopeDerivative a b c r
  let h' := form (a*(Q:ℤ)^2) ((3*a*r+b)*Q) D h j 1
  have exactVal : form a b c d r' 1=(Q:ℤ)*h' := by
    simpa [r',h',D] using normalized he j 1
  have rmod : (r':ZMod Q)=r := by simp [r']
  have ca := congrArg (Int.castRingHom (ZMod Q)) bez
  have cd := congrArg (Int.castRingHom (ZMod Q)) ds
  simp at ca cd
  have jmod : (j:ZMod Q)=j₀ := by simp [j,ca]
  have hmod : (h':ZMod Q)=1 := by
    simp only [h',form,D,one_pow,mul_one,Int.cast_add,Int.cast_mul,Int.cast_pow,
      Int.cast_natCast,ZMod.natCast_self,mul_zero,zero_mul,zero_pow (by decide : 2≠0),zero_add,jmod]
    simp only [j₀,Int.cast_mul,Int.cast_sub,Int.cast_one]
    linear_combination (1-(h:ZMod Q))*cd
  have cQ : IsCoprime (Q:ℤ) h' := (ZMod.coe_int_isUnit_iff_isCoprime ..).mp (hmod ▸ isUnit_one)
  let v := l*(1+m*(Q:ℤ))*r+(Q:ℤ)*l*j₀
  have ra : r'=a*v := by
    dsimp [r',j,v]
    linear_combination (-(1+m*(Q:ℤ))*r)*bez
  have ca' : IsCoprime a h' := by
    obtain ⟨e,f,eq⟩ := cop
    let U := a^3*v^3+b*a*v^2+c*v
    have val : (Q:ℤ)*h'=d+a*U := by
      rw [←exactVal,ra]; dsimp [form,U]; ring
    exact ⟨e-f*U,f*Q,by linear_combination eq+f*val⟩
  have derEq : ((slopeDerivative a b c r':ℤ):ZMod Q)=slopeDerivative a b c r := by
    simp only [slopeDerivative,Int.cast_add,Int.cast_mul,Int.cast_pow,rmod]
  refine ⟨r',h',rmod,exactVal,ca'.mul_left cQ.pow_left,?_⟩
  apply IsCoprime.symm
  apply (ZMod.coe_int_isUnit_iff_isCoprime ..).mp
  rw [derEq]
  exact (ZMod.coe_int_isUnit_iff_isCoprime ..).mpr (IsCoprime.symm (show IsCoprime (slopeDerivative a b c r) (Q:ℤ) from ⟨i,k,ds⟩))

theorem simple_root_prime (pv : TranslatedPrimeValues) {a b c d r : ℤ} (ha : a≠0)
    (hc : IsCoprime a d) (irr : Irreducible (polynomial a b c d))
    (Q : ℕ) (pos : 0<Q) (lead : IsCoprime (Q:ℤ) a)
    (root : (Q:ℤ)∣form a b c d r 1) (simple : IsCoprime (slopeDerivative a b c r) (Q:ℤ))
    (w : ℤ) (unit : IsCoprime (Q:ℤ) w) (L : ℕ) :
    ∃ (p : ℕ) (u v : ℤ), p.Prime ∧ L<p ∧ (p:ZMod Q)=w ∧
      (u:ZMod Q)=r ∧ (v:ZMod Q)=1 ∧ IsCoprime u v ∧ form a b c d u v=Q*p := by
  obtain ⟨r',h,rm,eqn,ends,der⟩ := prepare Q hc lead root simple
  obtain ⟨p,u,v,pp,big,pc,uc,vc,cop,val⟩ := prescribed_prime pv ha irr Q pos eqn ends der w unit L
  exact ⟨p,u,v,pp,big,pc,uc.trans rm,vc,cop,val⟩

/-- On one chart with bounded coordinate resultants, every prescribed simple
pole contributes its full multiplicity to each coordinate's denominator. -/
theorem reduced_prime (pv : TranslatedPrimeValues) {n R : ℤ} (Rn : R≠0)
    (A B C E : CubicPath.Point ℤ) (ha : A 3≠0) (hc : IsCoprime (A 3) (E 3))
    (irr : Irreducible (polynomial (A 3) (B 3) (C 3) (E 3)))
    (family : ∀ u v : ℤ, CubicPath.On n (TangentPencil.atBinary A B C E u v))
    (bound : ∀ u v k : ℤ, IsCoprime u v → k∣TangentPencil.atBinary A B C E u v 3 →
      ∀ i : Fin 3, k∣TangentPencil.atBinary A B C E u v i.castSucc → k∣R)
    (Q : ℕ) (pos : 0<Q) (lead : IsCoprime (Q:ℤ) (A 3)) (QR : IsCoprime (Q:ℤ) R)
    (r : ℤ) (root : (Q:ℤ)∣form (A 3) (B 3) (C 3) (E 3) r 1)
    (simple : IsCoprime (slopeDerivative (A 3) (B 3) (C 3) r) (Q:ℤ))
    (w : ℤ) (unit : IsCoprime (Q:ℤ) w) (L : ℕ) :
    ∃ (p : ℕ) (X : Fin 3 → ℤ), p.Prime ∧ L<p ∧ (p:ZMod Q)=w ∧
      X 0^3+X 1^3+X 2^3=n*((Q:ℤ)*p)^3 ∧
      ∀ i, IsCoprime ((Q:ℤ)*p) (X i) ∧
        (X i:ZMod Q)=TangentPencil.atBinary A B C E r 1 i.castSucc := by
  obtain ⟨p,u,v,pp,big,pc,um,vm,copr,val⟩ :=
    simple_root_prime pv ha hc irr Q pos lead root simple w unit (max L R.natAbs)
  let P := TangentPencil.atBinary A B C E u v
  have pz : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using pp)
  have pR : IsCoprime (p:ℤ) R := pz.coprime_iff_not_dvd.mpr fun h =>
    (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr Rn) (Int.natCast_dvd.mp h)))
      ((le_max_right _ _).trans_lt big)
  have copR := QR.mul_left pR
  have den : P 3=(Q:ℤ)*p := val
  have eq := family u v
  change P 0^3+P 1^3+P 2^3=n*(P 3)^3 at eq
  rw [den] at eq
  refine ⟨p,fun i => P i.castSucc,pp,(le_max_left _ _).trans_lt big,pc,eq,?_⟩
  intro i
  constructor
  · apply Int.isCoprime_iff_nat_coprime.mpr
    apply Nat.coprime_of_dvd
    intro t tp td tn
    have tZ : Prime (t:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using tp)
    have tD := Int.natCast_dvd.mpr td
    have tR := bound u v t copr (show (t:ℤ)∣P 3 by rw [den]; exact tD) i (Int.natCast_dvd.mpr tn)
    exact tZ.not_isUnit (copR.isUnit_of_dvd' tD tR)
  · simp [P,TangentPencil.atBinary,um,vm]

#print axioms reduced_prime
#print axioms prepare
#print axioms simple_root_prime
#print axioms normalized
#print axioms prescribed_prime
end ThreeCubesResearch.PrescribedPrimeFactorChart
