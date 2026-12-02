import CubicGapExceptionalTangentProjection
import CubicDenominatorGaps

/-! One ordinary center on every nonzero admissible surface whose
diagonal-node chart has a rational p-integral endpoint at every prime. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalIntegralPlaces
open CubicPath TangentPencil TangentLifts UniformPrimeProgressions

def Endpoint (n : ℤ) (P : Point ℤ) (p : ℕ) : Prop :=
  ∃ W R : Point ℤ, ∃ g : ℤ, g≠0 ∧ mix n P W=0 ∧ third n P W=scale g R ∧ ¬(p:ℤ)∣R 3

theorem lift_one (n : ℤ) (P : Point ℤ) (prim : PrimitiveNumerators P) (m : ℕ) (mn : m≠0)
    (U : Point (ZMod m)) (tan : mix (n:ZMod m) (reduce m P) U=0) (uz : U 3=0) :
    ∃ W : Point ℤ, mix n P W=0 ∧ W 3=0 ∧ reduce m W=U := by
  obtain ⟨W,wt,wz,red⟩ := TangentDirectionCRT.glue (ι:=Unit) (fun _ => m) (fun _ => mn)
    (fun i j h => False.elim (h (Subsingleton.elim i j))) n P prim (fun _ => U) (fun _ => tan) (fun _ => uz)
  exact ⟨W,wt,wz,red ()⟩

theorem small (n : ℤ) (P : Point ℤ) (g : ℕ) (hg : g=1 ∨ g=3)
    (pg : IsCoprime (g:ℤ) (P 3)) (prim : PrimitiveNumerators P)
    (localpoints : ∀ p : ℕ, p.Prime → p∣6 → Admits n P g 1 (if p=3 then g*9 else p)) :
    ∀ p : ℕ, p.Prime → p∣6 → Endpoint n P p := by
  let m := g*6
  have gn : (g:ℤ)≠0 := by rcases hg with h|h <;> simp [h]
  have mn : m≠0 := by rcases hg with h|h <;> simp [m,h]
  have support (p : ℕ) (hp : p.Prime) (dv : p∣m) : p∣6 := by
    rcases hg with eq|eq
    · simpa [m,eq] using dv
    · rcases hp.dvd_mul.mp dv with e|e
      · exact (eq ▸ e).trans (by decide : 3∣6)
      · exact e
  obtain ⟨U,ut,uz,ud⟩ := of_local prim hg mn (isCoprime_one_right) (fun p hp h => localpoints p hp (support p hp h))
  obtain ⟨W,wt,wz,red⟩ := lift_one n P prim m mn U ut uz
  let B := third n P W
  have em : ((B 3:ℤ):ZMod m)=(g:ZMod m) := by
    have h := congrFun (reduce_third m n P W) 3
    rw [red] at h
    simpa [B,reduce] using h.trans ud
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (B 3-(g:ℤ)) m).1 (by push_cast; rw [em,sub_self])
  have eqn : B 3=(g:ℤ)*(1+6*k) := by dsimp [m] at hk; push_cast at hk; linear_combination hk
  have bd : B 3=surface n W*P 3 := by simp [B,third,wz]
  have dg : (g:ℤ)∣surface n W := pg.dvd_of_dvd_mul_right (bd ▸ ⟨_,eqn⟩)
  have g3 : (g:ℤ)∣3 := by rcases hg with h|h <;> rw [h] <;> decide
  have div (j : Fin 4) : (g:ℤ)∣B j :=
    dvd_sub (dvd_mul_of_dvd_left dg _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left g3 _) _)
  choose R hR using div
  have r3 : R 3=1+6*k := mul_left_cancel₀ gn ((hR 3).symm.trans eqn)
  intro p pp dvd
  refine ⟨W,R,g,gn,wt,funext hR,?_⟩
  intro dv
  have p6 : (p:ℤ)∣6 := by exact_mod_cast dvd
  have p1 : (p:ℤ)∣1 := by simpa [r3] using dvd_sub dv (dvd_mul_of_dvd_left p6 k)
  exact pp.not_dvd_one (by exact_mod_cast p1)

theorem every_prime (n : ℤ) (P : Point ℤ) (g : ℕ) (on : On n P) (h6 : IsCoprime (6:ℤ) (P 3))
    (prim : PrimitiveNumerators P) (cop : ∀ i : Fin 3, IsCoprime (P 3) (P i.castSucc))
    (hg : g=1 ∨ g=3) (loc : ∀ p : ℕ, p.Prime → p∣6 → Admits n P g 1 (if p=3 then g*9 else p)) :
    ∀ p, p.Prime → Endpoint n P p := by
  have g6 : (g:ℤ)∣6 := by rcases hg with h|h <;> rw [h] <;> decide
  have pg : IsCoprime (g:ℤ) (P 3) := by obtain ⟨z,h⟩ := g6; rw [h] at h6; exact h6.of_mul_left_left
  obtain ⟨S,_,st⟩ := normal_section n P prim
  intro p pp
  by_cases large : 5≤p
  · obtain ⟨W,wt,d⟩ := away n P S p pp.ne_zero (by simpa [pp.primeFactors] using large) st on cop
    refine ⟨W,third n P W,1,one_ne_zero,wt,by funext i; simp [scale],?_⟩
    exact fun dv => (Int.prime_iff_natAbs_prime.mpr (by simpa using pp) : Prime (p:ℤ)).not_isUnit
      (d.isUnit_of_dvd' (dvd_refl _) dv)
  · exact small n P g hg pg prim loc p pp (by interval_cases p <;> norm_num at * )

#print axioms every_prime
end ThreeCubesResearch.CubicGapExceptionalIntegralPlaces
