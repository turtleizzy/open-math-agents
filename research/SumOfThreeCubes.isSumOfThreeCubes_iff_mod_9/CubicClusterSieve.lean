import CubicClusterRows

/-! A fixed finite set of translated cubics admits a simultaneous unit
value at every prime. It therefore admits a simultaneous unit value at
every prescribed modulus. -/
noncomputable section
namespace ThreeCubesResearch.CubicClusterSieve

open Finset Polynomial PrimeDenominatorForms SquarefreeCubicSector
open CubicClusterRows

def poly (f : Cubic) := CubicCancellation.cubic (f 0) (f 1) (f 2) (f 3)

theorem eval_poly (f : Cubic) (x : ℤ) : (poly f).eval x=evaluate f x 1 := by
  simp [poly,CubicCancellation.cubic,evaluate,form]

private theorem large_prime {k p : ℕ} (F : Fin k → Cubic) (hp : p.Prime) (big : 3*k<p)
    (units : ∀ i, (F i 0:ZMod p)≠0) :
    ∃ x : ℤ, ¬(p:ℤ)∣(∏ i, poly (F i)).eval x := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let G (i : Fin k) : (ZMod p)[X] := C (F i 0:ZMod p)*X^3+C (F i 1:ZMod p)*X^2+
    C (F i 2:ZMod p)*X+C (F i 3:ZMod p)
  have degree (i : Fin k) : (G i).natDegree=3 := by
    dsimp only [G]
    compute_degree!
    exact units i
  have nz (i : Fin k) : G i≠0 := by intro h; simpa [h] using degree i
  let Q := ∏ i, G i
  have qnz : Q≠0 := prod_ne_zero_iff.mpr (fun i _ => nz i)
  have qdeg : Q.natDegree=3*k := by
    dsimp only [Q]
    rw [natDegree_prod _ _ (fun i _ => nz i)]
    simp [degree,Nat.mul_comm]
  obtain ⟨z,hz⟩ := Q.exists_eval_ne_zero_of_natDegree_lt_card qnz (by
    rw [Cardinal.mk_fintype,ZMod.card,qdeg];exact_mod_cast big)
  refine ⟨z.val,fun hd => hz ?_⟩
  have van := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 hd
  have ev (i : Fin k) : (((poly (F i)).eval (z.val:ℤ):ℤ):ZMod p)=(G i).eval z := by
    simp [G,poly,CubicCancellation.cubic,Int.cast_add,Int.cast_mul,Int.cast_pow]
  simpa only [Q,eval_prod,Int.cast_prod,ev] using van

def smallModulus (a : ℤ) (k : ℕ) := a.natAbs*(3*k).factorial

theorem choose_rows {a b c d : ℤ} (ha : a≠0) (cp : IsCoprime a d) (k : ℕ) :
    ∃ r s : ℤ, ∃ t : Fin k → ℤ, Function.Injective t ∧ (∀ i, s-3*a*t i≠0) ∧
      ∀ p : ℕ, p.Prime → ∃ x : ℤ, ¬(p:ℤ)∣(∏ i, poly (row a b c d r s (t i))).eval x := by
  classical
  let N := smallModulus a k
  have npos : 0<N := Nat.mul_pos (Int.natAbs_pos.mpr ha) (Nat.factorial_pos _)
  have np : 1≤(N:ℤ) := by exact_mod_cast npos
  obtain ⟨r,unit⟩ := PrimeDenominatorClasses.primitive_unit_value (b:=b) (c:=c) cp N npos.ne'
  let s := 1-r-(N:ℤ)*(|1-r|+1)
  let t (i : Fin k) : ℤ := a*N*i.val
  have sn : s<0 := by
    have h := mul_le_mul_of_nonneg_right np (show 0≤|1-r|+1 by positivity)
    dsimp [s];linarith [le_abs_self (1-r)]
  have injective : Function.Injective t := by
    intro i j h
    apply Fin.ext
    exact_mod_cast (mul_left_cancel₀ (mul_ne_zero ha (by omega : (N:ℤ)≠0)) h :
      (i.val:ℤ)=j.val)
  have side (i : Fin k) : s-3*a*t i≠0 := by
    have z : 0≤3*a*t i := by
      change 0≤3*a*(a*(N:ℤ)*(i.val:ℤ))
      rw [show 3*a*(a*(N:ℤ)*(i.val:ℤ))=3*a^2*N*i.val by ring]
      positivity
    omega
  refine ⟨r,s,t,injective,side,?_⟩
  intro p hp
  by_cases div : p∣N
  · refine ⟨0,?_⟩
    let : Fact p.Prime := ⟨hp⟩
    have pd : (p:ℤ)∣(N:ℤ) := by exact_mod_cast div
    have hn : ((N:ℤ):ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr pd
    have non : (form a b c d r (1-r):ZMod p)≠0 := by
      intro h
      exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp) : Prime (p:ℤ)).not_isUnit
        (unit.isUnit_of_dvd' pd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h))
    intro all
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr all
    have each (i : Fin k) : (((poly (row a b c d r s (t i))).eval 0:ℤ):ZMod p)≠0 := by
      rw [eval_poly,value]
      simp only [s,t,form,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_one,
        Int.cast_ofNat,Int.cast_pow,hn,mul_zero,zero_mul,sub_zero,add_zero,zero_add,mul_one] at non ⊢
      exact non
    apply (Finset.prod_ne_zero_iff.mpr (fun i _ => each i))
    simpa only [eval_prod,Int.cast_prod] using zero
  · have an : (a:ZMod p)≠0 := by
      intro e
      apply div
      exact (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)).trans
        (dvd_mul_right ..)
    have big : 3*k<p := by
      by_contra! le
      exact div ((Nat.dvd_factorial hp.pos le).trans (dvd_mul_left ..))
    exact large_prime _ hp big (fun i => by rw [lead];exact an)

#print axioms choose_rows
end ThreeCubesResearch.CubicClusterSieve
