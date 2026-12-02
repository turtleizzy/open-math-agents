import UniformNormBezout

/-! A single progression gives primitive integral Eisenstein norms for every target. -/

namespace ThreeCubesResearch.UniformNormSlices
open Polynomial

private def firstNumerator {R : Type*} [CommRing R] (n h : R) : R :=
  -h^9+9*h^7+(3*n+27)*h^6+54*h^5+(72-18*n)*h^4+(72-3*n^2)*h^3+
    (27*n+54)*h^2+(9*n^2+9*n+27)*h+n^3+9*n+9

private theorem first_numerator {R : Type*} [CommRing R] (n h a : R) (cond : n=h^3-3*a) :
    9*constCoord n h a=firstNumerator n h := by
  subst n
  unfold constCoord mid firstNumerator
  ring

private theorem avoid {p : ℕ} [Fact p.Prime] (big : 11≤p) (n : ZMod p) :
    ∃ h : ZMod p, firstNumerator n h≠0 := by
  classical
  let f : (ZMod p)[X] := firstNumerator (C n) X
  have deg : f.natDegree=9 := by unfold f firstNumerator; compute_degree!
  have ne : f≠0 := by intro bad; simp [bad] at deg
  obtain ⟨h,hh⟩ := f.exists_eval_ne_zero_of_natDegree_lt_card ne (by
    rw [Cardinal.mk_fintype,ZMod.card,deg]
    exact_mod_cast (by omega : 9<p))
  exact ⟨h,by simpa [f,firstNumerator] using hh⟩

private theorem nonzero (n : ℤ) : resultantBound n≠0 := by
  intro bad
  have d : n∣resultantBound n+1 :=
    ⟨19683*n^5-39366*n^4+4374*n^3-2916*n^2-891*n-54,by unfold resultantBound;ring⟩
  rw [bad,zero_add] at d
  have d' : n.natAbs=1 := Nat.eq_one_of_dvd_one (Int.natAbs_dvd_natAbs.mpr d)
  rcases Int.natAbs_eq_iff.mp d' with rfl|rfl <;> norm_num [resultantBound] at bad

private theorem big_prime (n : ℤ) {p : ℕ} (hp : p.Prime) (dv : (p:ℤ)∣resultantBound n) :
    11≤p := by
  have hz : resultantBound (n:ZMod p)=0 := by
    simpa [resultantBound] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 dv
  have cases : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ 11≤p := by
    by_cases h : 11≤p
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    have bound : p≤10 := by omega
    interval_cases p <;> norm_num at *
  rcases cases with rfl|rfl|rfl|rfl|ok
  · exact (small_units.1 _ hz).elim
  · exact (small_units.2.1 _ hz).elim
  · exact (small_units.2.2.1 _ hz).elim
  · exact (small_units.2.2.2 _ hz).elim
  · exact ok

/-- The norm coordinates are primitive for every member of a single progression. -/
theorem primitive_progression (n : ℤ) : ∃ r L : ℤ, 0<L ∧ ∀ k : ℤ,
    let h := n+3*(r+L*k)
    let a := (h^3-n)/3
    norm (constCoord n h a) (omegaCoord n h a)=(third n h a)^3+n ∧
    IsCoprime (constCoord n h a) (omegaCoord n h a) := by
  classical
  let N := (resultantBound n).natAbs
  have nz : N≠0 := Int.natAbs_ne_zero.mpr (nonzero n)
  let I := {p // p ∈ N.primeFactors}
  have hp (i : I) := Nat.prime_of_mem_primeFactors i.property
  have hd (i : I) : (i.val:ℤ)∣resultantBound n := Int.natAbs_dvd_natAbs.mp
    (by simpa [N] using Nat.dvd_of_mem_primeFactors i.property)
  have good (i : I) : ∃ v : ZMod i.val, firstNumerator (n:ZMod i.val) (n+3*v)≠0 := by
    let : Fact i.val.Prime := ⟨hp i⟩
    have bg := big_prime n (hp i) (hd i)
    obtain ⟨h,hh⟩ := avoid bg (n:ZMod i.val)
    have three : (3:ZMod i.val)≠0 := by
      intro e
      have d := (ZMod.natCast_eq_zero_iff 3 i.val).mp e
      have le := Nat.le_of_dvd (by decide : 0<3) d
      omega
    refine ⟨(h-n)/3,?_⟩
    rwa [show (n:ZMod i.val)+3*((h-n)/3)=h by field_simp;ring]
  choose v hv using good
  have pair : Set.Pairwise (Finset.univ : Finset I) (fun (i j : I) => i.val.Coprime j.val) :=
    fun i _ j _ ne => (Nat.coprime_primes (hp i) (hp j)).2 (fun e => ne (Subtype.ext e))
  obtain ⟨r,hr⟩ := Nat.chineseRemainderOfFinset (fun i : I => (v i).val) (fun i => i.val)
    Finset.univ (fun i _ => (hp i).ne_zero) pair
  refine ⟨r,N,by exact_mod_cast Nat.pos_of_ne_zero nz,?_⟩
  intro k
  let w : ℤ := (r:ℤ)+N*k
  let h := n+3*w
  let a := (h^3-n)/3
  have cond : n=h^3-3*a := by
    have e := Int.ediv_mul_cancel (divisible_three n w)
    dsimp [a,h]; linarith
  refine ⟨norm_identity n h a cond,?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def]
  apply Nat.coprime_of_dvd
  intro p pp dx dy
  change p∣(constCoord n h a).natAbs at dx
  change p∣(omegaCoord n h a).natAbs at dy
  have DX : (p:ℤ)∣constCoord n h a := Int.natAbs_dvd_natAbs.mp (by simpa using dx)
  have DY : (p:ℤ)∣omegaCoord n h a := Int.natAbs_dvd_natAbs.mp (by simpa using dy)
  have D := common_divisor cond DX DY
  have pN : p∣N := by simpa [N] using Int.natAbs_dvd_natAbs.mpr D
  let i : I := ⟨p,Nat.mem_primeFactors.mpr ⟨pp,pN,nz⟩⟩
  let : NeZero i.val := ⟨(hp i).ne_zero⟩
  have hr' : (r:ZMod p)=v i := by
    have m : r≡(v i).val [MOD p] := hr i (Finset.mem_univ i)
    exact ((ZMod.natCast_eq_natCast_iff ..).2 m).trans (ZMod.natCast_zmod_val (v i))
  have hN : (N:ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).2 pN
  have H : (h:ZMod p)=(n:ZMod p)+3*(v i) := by
    dsimp [h,w]; push_cast; rw [hr',hN];ring
  have X0 : ((constCoord n h a:ℤ):ZMod p)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 DX
  have E0 := congrArg (Int.castRingHom (ZMod p)) (first_numerator n h a cond)
  change ((9*constCoord n h a:ℤ):ZMod p)=((firstNumerator n h:ℤ):ZMod p) at E0
  rw [Int.cast_mul,X0,mul_zero] at E0
  have E : firstNumerator (n:ZMod p) (h:ZMod p)=0 := by simpa [firstNumerator] using E0.symm
  exact hv i (H ▸ E)

#print axioms primitive_progression

end ThreeCubesResearch.UniformNormSlices
