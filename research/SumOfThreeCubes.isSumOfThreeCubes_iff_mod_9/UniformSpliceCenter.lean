import UniformCenterTransport
import SpliceShape
import PrescribedSpliceContent

/-! Global selection and primitive normalization from the two endpoints
of an integer polynomial path. -/
namespace ThreeCubesResearch.UniformPrimeProgressions
open Polynomial CubicPath TangentLifts PrescribedSplice

/-- The residue conditions a single endpoint must provide for a modulus
prime. The scalar is the content taken out at the opposite endpoint. -/
def CoversPlace (n e : ℤ) (g p : ℕ) (modulus scalar : ℤ) (X : Point ℤ) : Prop :=
  let l := if p=3 then g*9 else p
  (l:ℤ)∣modulus ∧ ¬(p:ℤ)∣X 3 ∧ Admits n X g (scalar*e) l

private theorem p_le_modulus {p g : ℕ} (hg : g=1 ∨ g=3) :
    (p:ℤ) ∣ ((if p=3 then g*9 else p : ℕ):ℤ) := by
  by_cases h : p=3
  · subst p
    rcases hg with rfl|rfl <;> decide
  · simp [h]

private theorem cop_factor {l m b : ℤ} (hl : l∣m) (hc : IsCoprime m b) : IsCoprime l b := by
  obtain ⟨k,rfl⟩ := hl
  exact hc.of_mul_left_left

private theorem localizes {n e b m : ℤ} {p g : ℕ} {X Q : Point ℤ}
    (hg : g=1 ∨ g=3) (hcop : IsCoprime m b) (hcong : ∀ i,b*Q i≡X i [ZMOD m])
    (hplace : CoversPlace n e g p m b X) :
    ¬(p:ℤ)∣Q 3 ∧ Admits n Q g e (if p=3 then g*9 else p) := by
  obtain ⟨hd,hX,hl⟩ := hplace
  refine ⟨fun d => hX (((hcong 3).of_dvd ((p_le_modulus (p:=p) hg).trans hd)).dvd_iff.mp
      (dvd_mul_of_dvd_right d _)),?_⟩
  exact scaled_endpoint (fun i => (hcong i).of_dvd hd) (cop_factor hd hcop) hl

theorem center_of_splice {n e a b m k : ℤ} {M g : ℕ} (F : Point ℤ[X]) (X Y : Point ℤ)
    (ha : a≠0) (hb : b≠0) (hm : m≠0) (hk : k≠0) (hc : IsCoprime (a*m) (b*k))
    (hg : g=1 ∨ g=3) (hF : ∀ t, On n (atParam F t))
    (h0 : ∀ i, (F i).eval 0=a*X i) (h1 : ∀ i, (F i).eval 1=b*Y i)
    (hD : (F 3).eval 0≠(F 3).eval 1)
    (s0 : X 0≠0) (s01 : X 0^2≠X 1^2) (s02 : X 0^2≠X 2^2) (s12 : X 1^2≠X 2^2)
    (bad : ∀ (p : ℕ), p.Prime → ∀ (t : ℤ) (i : Fin 3),
      (p:ℤ)∣(F i.castSucc).eval t → (p:ℤ)∣(F 3).eval t → (p:ℤ)∣m ∨ (p:ℤ)∣k)
    (bx : ∀ (p : ℕ), p.Prime → (p:ℤ)∣m → ∀ i : Fin 3, ¬((p:ℤ)∣X i.castSucc ∧ (p:ℤ)∣X 3))
    (by' : ∀ (p : ℕ), p.Prime → (p:ℤ)∣k → ∀ i : Fin 3, ¬((p:ℤ)∣Y i.castSucc ∧ (p:ℤ)∣Y 3))
    (num : ∀ (p : ℕ), p.Prime → (p:ℤ)∣n →
      ((p:ℤ)∣m ∧ ∃ i : Fin 3, ¬(p:ℤ)∣X i.castSucc) ∨
      ((p:ℤ)∣k ∧ ∃ i : Fin 3, ¬(p:ℤ)∣Y i.castSucc))
    (loc : ∀ p : ℕ, p.Prime → p∣6*M →
      CoversPlace n e g p m b X ∨ CoversPlace n e g p k a Y) : HasLocalCenter n M e := by
  obtain ⟨u,all⟩ := exact_content F X Y a b m k ha hb hc h0 h1 bad bx by'
  have ab := mul_ne_zero ha hb
  have hshape {i j : Fin 4} (hij : X i^2≠X j^2) : ((F i).eval 0)^2≠((F j).eval 0)^2 := by
    rw [h0,h0,mul_pow,mul_pow]
    exact fun he => hij (mul_left_cancel₀ (pow_ne_zero 2 ha) he)
  obtain ⟨v,fs,f01,f02,f12,fz,fp,fm⟩ := avoid_shape F u ((a*m)*(b*k)) (a*b)
    (mul_ne_zero (mul_ne_zero ha hm) (mul_ne_zero hb hk)) (h0 0 ▸ mul_ne_zero ha s0)
    (hshape s01) (hshape s02) (hshape s12) hD
  obtain ⟨Q,eq,qx,qy,cop⟩ := all v
  let T := u+v*((a*m)*(b*k))
  have eq' (i : Fin 4) : (F i).eval T=a*b*Q i := by simpa [T,mul_assoc] using eq i
  have Qon : On n Q := by
    have hs := hF T
    simp only [On,atParam,eq',mul_pow] at hs
    apply mul_left_cancel₀ (pow_ne_zero 3 ab)
    linear_combination hs
  have shape {i j : Fin 4} (hij : ((F i).eval T)^2≠((F j).eval T)^2) : Q i^2≠Q j^2 :=
    fun z => hij (by simp only [eq',mul_pow,z])
  have Q0 : Q 0≠0 := fun z => fs (by change (F 0).eval T=0; simp [eq',z])
  have large : 1<(Q 3).natAbs := by
    by_contra! h
    have split : Q 3=0 ∨ Q 3=1 ∨ Q 3= -1 := by omega
    rcases split with z|z|z
    · apply fz; change (F 3).eval T=0; simp [eq',z]
    · apply fp; change (F 3).eval T=a*b; simp [eq',z]
    · apply fm; change (F 3).eval T= -(a*b); simp [eq',z]
  have prim : PrimitiveNumerators Q := by
    apply primitive_from_bad_primes Qon (fun i => (cop i).symm)
    intro p hp hd
    rcases num p hp hd with ⟨dv,i,hh⟩|⟨dv,i,hh⟩
    · exact ⟨i,fun d => hh (((qx _).of_dvd dv).dvd_iff.mp (dvd_mul_of_dvd_right d _))⟩
    · exact ⟨i,fun d => hh (((qy _).of_dvd dv).dvd_iff.mp (dvd_mul_of_dvd_right d _))⟩
  have lc (p : ℕ) (hp : p.Prime) (hd : p∣6*M) :
      ¬(p:ℤ)∣Q 3 ∧ Admits n Q g e (if p=3 then g*9 else p) :=
    (loc p hp hd).elim
      (localizes hg hc.of_mul_left_right.of_mul_right_left qx)
      (localizes hg hc.symm.of_mul_left_right.of_mul_right_left qy)
  have hPD : IsCoprime (6*(M:ℤ)) (Q 3) := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def]
    apply Nat.coprime_of_dvd
    intro p hp d1 d2
    have d : p∣6*M := by simpa [Int.natAbs_mul] using d1
    exact (lc p hp d).1 (Int.natCast_dvd.2 d2)
  exact ⟨Q,g,Qon,large,hPD,Q0,shape f01,shape f02,shape f12,prim,
    fun i => (cop i).symm,hg,fun p hp hd => (lc p hp hd).2⟩

#print axioms center_of_splice
end ThreeCubesResearch.UniformPrimeProgressions
