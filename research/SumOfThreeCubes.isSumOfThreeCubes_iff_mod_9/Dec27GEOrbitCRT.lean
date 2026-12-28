import Dec27GEOrbitWild
import Dec26GUShanksForce
import Mathlib.Data.Nat.Factorization.Induction

/-! One coefficient for a prescribed finite set of local square tests. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit

variable {N : ℤ} {P : ℕ}

def Across (P : ℕ) (N a : ℤ) : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], q∣P → Choice q N a

theorem Across.move {a b : ℤ} (h : Across P N a) (e : b ≡ a [ZMOD (P:ℤ)^4]) :
    Across P N b := by
  intro q _ d
  exact (h q d).move (e.of_dvd (pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr d) 4))

theorem Across.coprime {a : ℤ} (h : Across P N a) : IsCoprime (P:ℤ) (a^3+1) := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  apply Nat.coprime_of_dvd
  intro q hq d
  let : Fact q.Prime := ⟨hq⟩
  rw [←Int.natCast_dvd]
  exact (h q d).1

private theorem initial (hn : Admissible N) (hp : 0<P) :
    ∃ a : ℤ, Across P N a := by
  induction P using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    refine ⟨0,?_⟩
    intro q pr d
    exact ((pr.out : q.Prime).not_dvd_one d).elim
  | prime_pow p k pr _ =>
    let : Fact p.Prime := ⟨pr⟩
    obtain ⟨a,h⟩ := select_prime N hn p
    refine ⟨a,?_⟩
    intro q hq d
    have e := (Nat.prime_dvd_prime_iff_eq hq.out pr).mp (hq.out.dvd_of_dvd_pow d)
    subst q
    exact h
  | coprime a b ha hb ab ih ij =>
    obtain ⟨x,h⟩ := ih (by omega)
    obtain ⟨y,g⟩ := ij (by omega)
    have cp : IsCoprime (a:ℤ) b := by simpa [Int.isCoprime_iff_nat_coprime] using ab
    obtain ⟨z,zx,zy⟩ := GUShanks.simultaneous
      (show IsCoprime ((a:ℤ)^4) ((b:ℤ)^4) from cp.pow_left.pow_right) x y
    refine ⟨z,?_⟩
    intro q pr d
    rcases pr.out.dvd_mul.mp d with l|l
    · exact h.move zx q l
    exact g.move zy q l

theorem select (hn : Admissible N) (hp : 0<P) (H : ℤ) :
    ∃ a : ℤ, H<a ∧ Across P N a := by
  obtain ⟨b,h⟩ := initial hn hp
  let k := |H| + |b|+1
  have hk : H-b<k := by
    unfold k
    linarith only [le_abs_self H,neg_le_abs b]
  have d : H-b<(P:ℤ)^4*k := hk.trans_le
    (le_mul_of_one_le_left (by unfold k;positivity) (by have : 0<(P:ℤ)^4 := by positivity
                                                        omega))
  exact ⟨b+(P:ℤ)^4*k,by linarith,h.move (Int.modEq_iff_dvd.mpr ⟨-k,by ring⟩)⟩

theorem trim (hp : 0<P) (n : ℤ) :
    ∃ K : ℕ, 0<K ∧ IsCoprime (K:ℤ) n ∧ K∣P^4 ∧
      ∀ q : ℕ, q.Prime → q∣P → ¬(q:ℤ)∣n → q^4∣K := by
  induction P using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨1,by decide,by simpa using (isCoprime_one_left (x:=n)),one_dvd _,fun _ h d => (h.not_dvd_one d).elim⟩
  | prime_pow p k pr _ =>
    by_cases h : (p:ℤ)∣n
    · refine ⟨1,by decide,by simpa using (isCoprime_one_left (x:=n)),one_dvd _,?_⟩
      intro q hq d g
      have e := (Nat.prime_dvd_prime_iff_eq hq pr).mp (hq.dvd_of_dvd_pow d)
      exact (g (e ▸ h)).elim
    refine ⟨(p^k)^4,by positivity,?_,dvd_refl _,fun _ _ d _ => pow_dvd_pow_of_dvd d 4⟩
    rw [Nat.cast_pow,Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.mp pr).coprime_iff_not_dvd.mpr h).pow_left.pow_left
  | coprime a b ha hb _ ih ij =>
    obtain ⟨x,hx,fx,dx,kx⟩ := ih (by omega)
    obtain ⟨y,hy,fy,dy,ky⟩ := ij (by omega)
    refine ⟨x*y,by positivity,by rw [Nat.cast_mul];exact fx.mul_left fy,
      by rw [mul_pow];exact mul_dvd_mul dx dy,?_⟩
    intro q hq d g
    rcases hq.dvd_mul.mp d with l|l
    · exact dvd_mul_of_dvd_left (kx q hq l g) _
    exact dvd_mul_of_dvd_right (ky q hq l g) _

#print axioms select
#print axioms trim
end ThreeCubesResearch.GURec.State.Shift.Orbit
