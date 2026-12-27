import Dec27CRLocal
import Dec26PatchCRT

/-! One integral line meeting the target level modulo any prescribed
integer. Its slope parameter is odd and divisible by five. -/
namespace ThreeCubesResearch.CubicReturn.Line

variable {n M a u r : ℤ}

theorem congr {a' u' r' : ℤ} (ha : a ≡ a' [ZMOD M]) (hu : u ≡ u' [ZMOD M])
    (hr : r ≡ r' [ZMOD M]) :
    4*(r^3-n)-B a*u^3 ≡ 4*(r'^3-n)-B a'*u'^3 [ZMOD M] :=
  (((hr.pow 3).sub (Int.ModEq.refl n)).mul_left 4).sub
    (((ha.pow 6).sub (Int.ModEq.refl 1)).mul (hu.pow 3))

theorem raise (hm : 0<M) (x y : ℤ) : ∃ t : ℤ, y≤t ∧ t ≡ x [ZMOD M] := by
  let j := |x|+|y|+1
  have hj : 0<j := by unfold j;positivity
  refine ⟨x+M*j,?_,Int.modEq_iff_dvd.mpr ⟨-j,by ring⟩⟩
  have h := mul_le_mul_of_nonneg_right (show 1≤M by omega) hj.le
  unfold j at *
  have := neg_le_abs x
  have := le_abs_self y
  omega

structure Seed (n M a u r : ℤ) : Prop where
  hm : 0<M
  ha : 10≤a
  hu : 0<u
  hr : 0<r
  odd : 2∣a-1
  five : 5∣a
  aim : 20*M ∣ 4*(r^3-n)-B a*u^3

theorem seed (hm : 0<M) (hn : valid n) : ∃ a u r : ℤ, Seed n M a u r := by
  let N := (20*M).natAbs
  have nv : (N:ℤ)=20*M := by unfold N;rw [Int.natCast_natAbs,abs_of_pos (by positivity)]
  have pos : 0<(N:ℤ) := by rw [nv];positivity
  have nz : N≠0 := by omega
  let md (q : ℕ) := (q:ℤ)^(N.factorization q+2)
  have row (q : ℕ) : ∃ a u r : ℤ, q∈N.primeFactors →
      md q ∣ 4*(r^3-n)-B a*u^3 ∧ (2∣md q → 2∣a-1) ∧ (5∣md q → 5∣a) := by
    by_cases h : q∈N.primeFactors
    · have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors h⟩
      obtain ⟨a,u,r,e⟩ := local_prime (p:=q) n hn (N.factorization q+2)
      exact ⟨a,u,r,fun _ => e⟩
    exact ⟨0,0,0,fun e => (h e).elim⟩
  choose a u r rows using row
  obtain ⟨a₀,ha₀⟩ := CubicPatch.combine N a
  obtain ⟨u₀,hu₀⟩ := CubicPatch.combine N u
  obtain ⟨r₀,hr₀⟩ := CubicPatch.combine N r
  obtain ⟨A,hA,dA⟩ := raise pos a₀ 10
  obtain ⟨U,hU,dU⟩ := raise pos u₀ 1
  obtain ⟨R,hR,dR⟩ := raise pos r₀ 1
  have h2 : 2∈N.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,by omega,nz⟩
  have h5 : 5∈N.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,by omega,nz⟩
  refine ⟨A,U,R,hm,hA,by omega,by omega,?_,?_,?_⟩
  · have d : (2:ℤ)∣md 2 := dvd_pow (dvd_refl _) (by omega)
    have v := (dA.of_dvd (show (2:ℤ)∣N by omega)).trans ((ha₀ 2 h2).of_dvd d)
    have r₁ := (rows 2 h2).2.1 d
    have r₂ := Int.modEq_iff_dvd.mp v
    omega
  · have d : (5:ℤ)∣md 5 := dvd_pow (dvd_refl _) (by omega)
    have v := (dA.of_dvd (show (5:ℤ)∣N by omega)).trans ((ha₀ 5 h5).of_dvd d)
    have r₁ := (rows 5 h5).2.2 d
    have r₂ := Int.modEq_iff_dvd.mp v
    omega
  rw [←nv]
  have good : 4*(R^3-n)-B A*U^3 ≡ 0 [ZMOD (N:ℤ)] := by
    apply (congr dA dU dR).trans
    apply CubicPatch.reassemble nz
    intro q hq
    apply (congr (ha₀ q hq) (hu₀ q hq) (hr₀ q hq)).trans
    rw [Int.modEq_iff_dvd,zero_sub,dvd_neg]
    exact (rows q hq).1
  simpa using Int.modEq_iff_dvd.mp good.symm

#print axioms seed
end ThreeCubesResearch.CubicReturn.Line
