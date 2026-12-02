import UniformSeedData
import UniformParameter
import UniformRichmondShape

namespace ThreeCubesResearch.UniformAssembly
open CubicPath UniformEndpoints UniformRichmond UniformPrimeProgressions UniformProjection UniformFirstPath

def control {n e : ℤ} (D : SeedData n e) (M : ℕ) := (6*M)*(D.k.natAbs*(D.Y 3).natAbs*D.a.natAbs)

theorem control_ne {n e : ℤ} (D : SeedData n e) {M : ℕ} (hM : M≠0) : control D M≠0 := by
  simp [control,hM,D.k_ne,D.Y_ne,D.a_ne]

theorem control_dvd {n e : ℤ} (D : SeedData n e) (M p : ℕ) :
    (p∣6*M ∨ (p:ℤ)∣D.k ∨ (p:ℤ)∣D.Y 3 ∨ (p:ℤ)∣D.a) → p∣control D M := by
  intro h
  rcases h with h|h|h|h
  · exact dvd_mul_of_dvd_left h _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.natCast_dvd.1 h) _) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd.1 h) _) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Int.natCast_dvd.1 h) _) _

def Good {n e : ℤ} (D : SeedData n e) (M p : ℕ) (s : ZMod p) :=
  s≠0 ∧ H (D.k:ZMod p) s≠0 ∧ (p∣6*M →
    Value (n:ZMod p) (X D.j (D.l:ZMod p) (D.d:ZMod p) (D.k:ZMod p) s)
      (((D.g:ZMod p)*(D.b:ZMod p)*(e:ZMod p))*s^18))

theorem good_exists {n e : ℤ} (D : SeedData n e) (M : ℕ) (he : IsCoprime (6*(M:ℤ)) e)
    (p : ℕ) (hp : p.Prime) (h3 : p≠3) : ∃ s : ZMod p, Good D M p s := by
  letI : Fact p.Prime := ⟨hp⟩
  have nz := D.away p hp h3
  have unit (x : ℤ) (h : ¬(p:ℤ)∣x) : (x:ZMod p)≠0 := fun z => h ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 z)
  let t : ZMod p := (D.g:ZMod p)*(D.b:ZMod p)*(e:ZMod p)
  let r : ZMod p := if t=0 then 1 else t
  have hr : r≠0 := by by_cases h : t=0 <;> simp [r,h]
  obtain ⟨s,hs,hD,raw⟩ := UniformRichmond.field h3 (D.k:ZMod p) (n:ZMod p) (unit _ nz.1)
    (unit _ nz.2.2) hr
  have hh : H (D.k:ZMod p) s≠0 := by
    rw [show curve (D.d:ZMod p) (D.k:ZMod p) s 1 3=(D.d:ZMod p)*s^2*H (D.k:ZMod p) s by simp [curve,H]] at hD
    exact (mul_ne_zero_iff.mp hD).2
  refine ⟨s,hs,hh,fun hm => ?_⟩
  have hM : (6*(M:ℤ):ℤ)=(↑(6*M):ℤ) := by norm_cast
  have ez : (e:ZMod p)≠0 := by
    obtain ⟨x,y,bez⟩ := he
    have vv := congrArg (Int.castRingHom (ZMod p)) bez
    have zm : ((6*M:ℕ):ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).2 hm
    rw [hM] at vv
    have zm2 : (6:ZMod p)*(M:ZMod p)=0 := by simpa using zm
    intro ze
    simpa [zm2,ze] using vv
  have gz : (D.g:ZMod p)≠0 := by
    have q3 : (3:ZMod p)≠0 := fun h => h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 ((CharP.cast_eq_zero_iff _ p 3).1 h))
    rcases D.divisor with h|h <;> simpa [h] using (by first | exact q3 | exact one_ne_zero (α:=ZMod p))
  have ht : t≠0 := mul_ne_zero (mul_ne_zero gz (unit _ nz.2.1)) ez
  simpa only [r,if_neg ht,t] using values D.j _ _ _ _ raw

theorem choose {n e : ℤ} (D : SeedData n e) {M : ℕ} (hM : M≠0) (he : IsCoprime (6*(M:ℤ)) e)
    (Q : Polynomial ℤ) (hq : Q≠0) :
    ∃ s : ℤ, (s:ZMod 9)=D.atNine ∧ Q.eval s≠0 ∧
      ∀ p : ℕ, p.Prime → p≠3 → p∣control D M → Good D M p s :=
  UniformParameter.select (control_ne D hM) _ _ (fun p hp h3 _ => good_exists D M he p hp h3) Q hq

#print axioms choose
end ThreeCubesResearch.UniformAssembly
