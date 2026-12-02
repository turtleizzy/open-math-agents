import CubicGapExceptionalAuxiliaryConic
import CubicGapExceptionalAuxiliaryWindow
import GoodPrimeProgressions

/-! The moving cubic for every irreducible tangent binary cubic admits
an auxiliary prime and an actual residue point certifying nonsquare Pell
discriminant, with any finite shift exceptions removed. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalAuxiliaryPoint
open CubicGapExceptionalContraction CubicGapExceptionalNullEliminant CubicGapExceptionalCubicCriteria Polynomial

def lp (a b c d k : ℤ) : ℤ[X] := level (a:ℤ[X]) b c d k X 1

theorem lp_ne (a b c d k : ℤ) (az : a≠0) (kn : k≠0) : lp a b c d k≠0 := by
  have id : lp a b c d k=C (b*k^2)+C (3*a*k^2+2*c*k)*X+C (2*b*k+3*d)*X^2+C c*X^3 := by
    dsimp [lp,level,polar]; simp [map_add,map_mul,map_ofNat]; ring
  intro z
  have h := z.symm.trans id
  have e₁ := congrArg (fun p : ℤ[X] => p.coeff 1) h
  have e₃ := congrArg (fun p : ℤ[X] => p.coeff 3) h
  simp only [coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow,coeff_zero] at e₁ e₃
  norm_num at e₁ e₃
  simp [←e₃,az,kn] at e₁

theorem map_eval {K L : Type*} [Field K] [Field L] (f : K→+*L) (B : ℤ[X]) (z : K) :
    f (B.eval₂ (Int.castRingHom K) z)=B.eval₂ (Int.castRingHom L) (f z) := by
  induction B using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial m t => simp [eval₂_monomial]

theorem exists_point (a b c d k M : ℤ) (N : ℕ) (avoid : ℤ[X])
    (az : a≠0) (kn : k≠0) (mn : M≠0) (nz : avoid≠0) (irr : Irreducible (P a b c d)) :
    ∃ p : ℕ, p.Prime ∧ N<p ∧ ¬(p:ℤ)∣M ∧
      ∃ x y s : ZMod p, exceptional (a:ZMod p) b c d k x y s 1=0 ∧
      exceptional (a:ZMod p) b c d k k s ((k:ZMod p)*y) x≠0 ∧
      ¬IsSquare (((b:ZMod p)*s+c)^2-(3*(a:ZMod p)*s+b)*((c:ZMod p)*s+3*d)) ∧
      avoid.eval₂ (Int.castRingHom (ZMod p)) s≠0 := by
  obtain ⟨H,hn,separate⟩ := CubicGapExceptionalNullEliminant.uniform a b c d k az kn irr
  let A := b^2-3*a*c
  let B := b*c-9*a*d
  let C₀ := c^2-3*b*d
  have pi : P a b c d=PrimeDenominatorForms.polynomial a b c d := by
    dsimp [P,cubic,PrimeDenominatorForms.polynomial]; simp [C_eq_intCast]
  have dn : BinaryCubicValues.discriminant a b c d≠0 :=
    GoodPrimeProgressions.discriminant_ne_zero (f:=![a,b,c,d]) az (pi ▸ irr)
  have disc : B^2-4*A*C₀≠0 := by
    have eqn : B^2-4*A*C₀= -3*BinaryCubicValues.discriminant a b c d := by dsimp [A,B,C₀,BinaryCubicValues.discriminant]; ring
    rw [eqn]; exact mul_ne_zero (by norm_num) dn
  obtain ⟨p,pp,hp,away,two,w,s,wn,ws,ns,pass⟩ := CubicGapExceptionalAuxiliaryWindow.exists_residue A B C₀ k M
    (avoid*H*lp a b c d k) (max 8 N) disc kn mn (mul_ne_zero (mul_ne_zero nz hn) (lp_ne _ _ _ _ _ az kn))
  letI : Fact p.Prime := ⟨pp⟩
  simp only [eval₂_mul,mul_ne_zero_iff] at pass
  have lev : level (a:ZMod p) b c d k s 1≠0 := by
    let f := eval₂RingHom (Int.castRingHom (ZMod p)) s
    have ev : f (lp a b c d k)=level (a:ZMod p) b c d k s 1 := by
      have fx : f X=s := by simp [f]
      simp only [lp,level,polar,map_mul,map_add,map_intCast,map_ofNat,map_pow,map_one,fx]
    exact ev ▸ pass.2
  have ns' : ¬IsSquare (((b:ZMod p)*s+c)^2-(3*(a:ZMod p)*s+b)*((c:ZMod p)*s+3*d)) := by
    have eqn : ((b:ZMod p)*s+c)^2-(3*(a:ZMod p)*s+b)*((c:ZMod p)*s+3*d)=(A:ZMod p)*s^2+B*s+C₀ := by
      dsimp [A,B,C₀]; push_cast; ring
    rwa [eqn]
  obtain ⟨x,y,mov,reg⟩ := CubicGapExceptionalAuxiliaryConic.exists_point (a:ZMod p) b c d k s w two ws wn lev ns'
    (by rw [ZMod.card]; omega) (by
      intro L _ f z root bad
      obtain good := separate L (f s) z (by simpa only [map_intCast] using bad) (by simpa only [map_intCast] using root)
      rw [←map_eval f] at good
      exact f.injective.ne pass.1.2 (by simpa using good))
  exact ⟨p,pp,(le_max_right ..).trans_lt hp,away,x,y,s,mov,reg,ns',pass.1.1⟩

#print axioms exists_point
end ThreeCubesResearch.CubicGapExceptionalAuxiliaryPoint
