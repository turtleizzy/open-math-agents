import Dec27GEAngleGood
import Dec27GESeparatedLocal

/-! The norm-21 angle supplies all residue classes omitted by the first
separated norm on levels prime to three. Both are sufficient integral
conditions, and no local-to-global implication is assumed. -/

namespace ThreeCubesResearch.Dec27GE.Angle
open GUShanks

theorem near_two {m : ℤ} (h : m%8=4) : Near 2 m := by
  obtain ⟨r,hr⟩ := (show (4:ℤ)∣m by omega)
  have odd : (r:ZMod 2)=1 := by
    simpa using (ZMod.intCast_eq_intCast_iff r 1 2).mpr
      (show r ≡ 1 [ZMOD 2] by unfold Int.ModEq;omega)
  obtain ⟨t,ht⟩ := Separated.power_lift 5 r 3 (1:ZMod 2)
    (by rw [odd];decide) (by decide) (by decide) one_ne_zero
  refine ⟨0,t,1,0,?_⟩
  rw [small,hr]
  push_cast at ht ⊢
  linear_combination 4*ht

private theorem seed_three (m : ℤ) (h : ¬3∣m) :
    ∃ a t : ℤ, 9 ∣ m-F a t 1 0 := by
  have cases : 9 ∣ m-20 ∨ 9 ∣ m-(-20) ∨ 9 ∣ m-23 ∨ 9 ∣ m-(-23) ∨
      9 ∣ m-161 ∨ 9 ∣ m-(-161) := by omega
  rcases cases with e|e|e|e|e|e
  · exact ⟨0,1,by rwa [show F (0:ℤ) 1 1 0=20 by decide]⟩
  · exact ⟨0,-1,by rwa [show F (0:ℤ) (-1) 1 0= -20 by decide]⟩
  · exact ⟨1,1,by rwa [show F (1:ℤ) 1 1 0=23 by decide]⟩
  · exact ⟨-1,-1,by rwa [show F (-1:ℤ) (-1) 1 0= -23 by decide]⟩
  · exact ⟨-1,1,by rwa [show F (-1:ℤ) 1 1 0=161 by decide]⟩
  · exact ⟨1,-1,by rwa [show F (1:ℤ) (-1) 1 0= -161 by decide]⟩

theorem near_three {m : ℤ} (h : ¬3∣m) : Near 3 m := by
  obtain ⟨a,t,e⟩ := seed_three m h
  obtain ⟨r,hr⟩ := Separated.cube_three (by omega) e
  refine ⟨r*a,r*t,1,0,?_⟩
  rw [homogeneous,mul_comm]
  rw [small] at hr ⊢
  push_cast at hr
  exact hr

variable {p : ℕ} [Fact p.Prime]

theorem reduce (k : ℕ) {m : ℤ} (h : Near p m) :
    ∃ S d u v : ℤ, (p:ℤ)^k ∣ F S d u v-m := by
  obtain ⟨S,d,u,v,e⟩ := h
  let f : ℤ_[p] →+* ZMod (p^k) := PadicInt.toZModPow k
  refine ⟨(f S).val,(f d).val,(f u).val,(f v).val,?_⟩
  rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold F at *
  push_cast
  simp only [ZMod.natCast_zmod_val]
  exact sub_eq_zero.mpr (by simpa [map_ofNat] using congrArg f e)

theorem prime_power (m : ℤ) (h : ¬3∣m) (h2 : m%8=4)
    (p k : ℕ) [Fact p.Prime] : ∃ S d u v : ℤ, (p:ℤ)^k ∣ F S d u v-m := by
  apply reduce (p:=p) k
  by_cases e : p=2
  · subst p
    exact near_two h2
  by_cases f : p=3
  · subst p
    exact near_three h
  have prime : p.Prime := Fact.out
  have lo := prime.two_le
  have ne : p≠4 := by intro g; rw [g] at prime; exact (by decide : ¬Nat.Prime 4) prime
  exact near_good (by omega) m

theorem map_mod {n : ℕ} {S d u v S' d' u' v' : ℤ}
    (s : S ≡ S' [ZMOD (n:ℤ)]) (e : d ≡ d' [ZMOD (n:ℤ)])
    (a : u ≡ u' [ZMOD (n:ℤ)]) (b : v ≡ v' [ZMOD (n:ℤ)]) :
    F S d u v ≡ F S' d' u' v' [ZMOD (n:ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff] at *
  unfold F
  push_cast
  rw [s,e,a,b]

theorem congruence (m : ℤ) (h : ¬3∣m) (h2 : m%8=4)
    (N : ℕ) (hN : 0<N) : ∃ S d u v : ℤ, m ≡ F S d u v [ZMOD (N:ℤ)] := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨0,0,0,0,by unfold Int.ModEq; simp⟩
  | prime_pow p k hp hk =>
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨S,d,u,v,e⟩ := prime_power m h h2 p k
    exact ⟨S,d,u,v,Int.modEq_iff_dvd.mpr (by simpa using e)⟩
  | coprime a b ha hb ab ih ij =>
    obtain ⟨S,d,u,v,e⟩ := ih (by omega)
    obtain ⟨T,f,x,y,g⟩ := ij (by omega)
    have cp : IsCoprime (a:ℤ) b := by simpa [Int.isCoprime_iff_nat_coprime] using ab
    obtain ⟨p,p₁,p₂⟩ := simultaneous cp S T
    obtain ⟨q,q₁,q₂⟩ := simultaneous cp d f
    obtain ⟨r,r₁,r₂⟩ := simultaneous cp u x
    obtain ⟨s,s₁,s₂⟩ := simultaneous cp v y
    refine ⟨p,q,r,s,?_⟩
    rw [Nat.cast_mul]
    exact combine cp (e.trans (map_mod p₁ q₁ r₁ s₁).symm) (g.trans (map_mod p₂ q₂ r₂ s₂).symm)

theorem scaled (p k : ℕ) [Fact p.Prime] (hp : 5≤p) (m : ℤ) :
    ∃ S D u v : ℤ, (p:ℤ)^k ∣
      D*((u*(D*u^2-42*S)+81*v*(D*v^2-2*S))^2+2700*v^2*(D*v^2-2*S)^2)+400*(S^3-m) := by
  obtain ⟨a,t,u,v,h⟩ := reduce k (near_good hp m)
  refine ⟨a*(u^2-u*v+v^2),2*(a+10*t),u,v,?_⟩
  refine dvd_trans h ⟨400,?_⟩
  unfold F
  ring

def Either (m : ℤ) : Prop :=
  (∃ S d u v : ℤ, Separated.F S d u v=m) ∨ (∃ a t u v : ℤ, F a t u v=m)

theorem sufficient {m : ℤ} (h : Either m) : ∃ x y z : ℤ, x^3+y^3+z^3=3*m := by
  rcases h with ⟨S,d,u,v,e⟩|⟨a,t,u,v,e⟩
  · exact Separated.lift e
  · exact lift e

theorem approximants (m : ℤ) (h : ¬3∣m) (N : ℕ) (hN : 0<N) :
    ∃ k : ℤ, Either k ∧ (N:ℤ)∣k-m := by
  by_cases h2 : m%8=4
  · obtain ⟨a,t,u,v,e⟩ := congruence m h h2 N hN
    exact ⟨_,Or.inr ⟨a,t,u,v,rfl⟩,Int.modEq_iff_dvd.mp e⟩
  obtain ⟨a,t,u,v,e⟩ := Separated.congruence m h h2 N hN
  exact ⟨_,Or.inl ⟨a,t,u,v,rfl⟩,Int.modEq_iff_dvd.mp e⟩

#print axioms prime_power
#print axioms congruence
#print axioms scaled
#print axioms sufficient
#print axioms approximants

end ThreeCubesResearch.Dec27GE.Angle
