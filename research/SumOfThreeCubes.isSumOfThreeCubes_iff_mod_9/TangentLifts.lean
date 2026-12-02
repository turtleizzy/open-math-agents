import TangentPencil
import TangentReduction
import Mathlib.Data.Nat.ChineseRemainder

/-! Integral tangent directions with prescribed reductions. A primitive
normal vector gives an integral projection onto the tangent plane. -/

namespace ThreeCubesResearch.TangentLifts

open CubicPath TangentPencil

def PrimitiveNumerators (P : Point ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ i : Fin 3, ¬(p:ℤ) ∣ P i.castSucc

theorem normal_section (n : ℤ) (P : Point ℤ) (hP : PrimitiveNumerators P) :
    ∃ S : Point ℤ, S 3=0 ∧ mix n P S=1 := by
  let a := P 0^2
  let b := P 1^2
  let c := P 2^2
  let g : ℤ := Int.gcd a b
  have hc : IsCoprime g c := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def]
    apply Nat.coprime_of_dvd
    intro p hp hd hpc
    have toInt {v : ℤ} (h : p ∣ v.natAbs) : (p:ℤ) ∣ v :=
      Int.natAbs_dvd_natAbs.mp (by simpa using h)
    have pg := toInt hd
    have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
    obtain ⟨i,hi⟩ := hP p hp
    fin_cases i
    · exact hi (pp.dvd_of_dvd_pow (pg.trans (Int.gcd_dvd_left a b)))
    · exact hi (pp.dvd_of_dvd_pow (pg.trans (Int.gcd_dvd_right a b)))
    · exact hi (pp.dvd_of_dvd_pow (toInt hpc))
  obtain ⟨u,v,huv⟩ := hc
  refine ⟨![u*Int.gcdA a b,u*Int.gcdB a b,v,0],rfl,?_⟩
  change a*(u*Int.gcdA a b)+b*(u*Int.gcdB a b)+c*v-n*P 3^2*0=1
  linear_combination huv-u*(Int.gcd_eq_gcd_ab a b)

def retract {R : Type*} [CommRing R] (n : R) (P S W : Point R) :=
  lin 1 (-mix n P W) W S

theorem retract_mem {R : Type*} [CommRing R] {n : R} {P S : Point R}
    (hs : mix n P S=1) (W : Point R) : mix n P (retract n P S W)=0 := by
  rw [retract,mix_lin,hs]; ring

def reduce (p : ℕ) (P : Point ℤ) : Point (ZMod p) := fun i => P i

theorem reduce_mix (p : ℕ) (n : ℤ) (P W : Point ℤ) :
    ((mix n P W : ℤ) : ZMod p)=mix (n:ZMod p) (reduce p P) (reduce p W) := by
  simp [mix,reduce]

theorem reduce_third (p : ℕ) (n : ℤ) (P W : Point ℤ) :
    reduce p (third n P W)=third (n:ZMod p) (reduce p P) (reduce p W) := by
  funext i; simp [third,surface,reduce,mix]

theorem reduce_retract (p : ℕ) (n : ℤ) (P S W : Point ℤ)
    (he : mix (n:ZMod p) (reduce p P) (reduce p W)=0) :
    reduce p (retract n P S W)=reduce p W := by
  have hz : ((mix n P W : ℤ) : ZMod p)=0 := (reduce_mix ..).trans he
  funext i
  simp [reduce,retract,lin,hz]

private theorem local_good (n : ℤ) (P : Point ℤ) (p : ℕ) (hp : p.Prime) (h5 : 5≤p)
    (hP : On n P) (hc : ∀ i : Fin 3, IsCoprime (P 3) (P i.castSucc)) :
    ∃ W : Point (ZMod p), mix (n:ZMod p) (reduce p P) W=0 ∧
      third (n:ZMod p) (reduce p P) W 3≠0 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2:ZMod p)≠0 := by
    intro h
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 h
    have := Nat.le_of_dvd (by decide) hd
    omega
  have h3 : (3:ZMod p)≠0 := by
    intro h
    have hd : p ∣ 3 := (CharP.cast_eq_zero_iff (ZMod p) p 3).1 h
    have := Nat.le_of_dvd (by decide) hd
    omega
  let Q := reduce p P
  have hs : On (n:ZMod p) Q := by
    unfold On at *
    simpa [Q,reduce] using congrArg (Int.castRingHom (ZMod p)) hP
  have good := TangentReduction.good_iff h2 h3 hs
  have hq : Q 3≠0 ∨ (Q 0≠0 ∧ Q 1≠0 ∧ Q 2≠0) := by
    by_cases hd : Q 3=0
    · right
      have hn (i : Fin 3) : Q i.castSucc≠0 := by
        intro hi
        obtain ⟨a,b,he⟩ := hc i
        have hh := congrArg (Int.castRingHom (ZMod p)) he
        change (P 3:ZMod p)=0 at hd
        change (P i.castSucc:ZMod p)=0 at hi
        simp [hd,hi] at hh
      exact ⟨hn 0,hn 1,hn 2⟩
    · exact Or.inl hd
  obtain ⟨x,y,z,w,ht,hv⟩ := good.2 hq
  refine ⟨![x,y,z,w],sub_eq_zero.mpr ht,?_⟩
  simpa [third,surface,mix,Q,mul_comm,mul_assoc,mul_left_comm] using hv

/-- Select one integral tangent vector for which every prime divisor of M
gives a nonzero denominator. All primes in M are at least five. -/
theorem away (n : ℤ) (P S : Point ℤ) (M : ℕ) (hM : M≠0)
    (h5 : ∀ p ∈ M.primeFactors, 5≤p) (hs : mix n P S=1) (hP : On n P)
    (hc : ∀ i : Fin 3, IsCoprime (P 3) (P i.castSucc)) :
    ∃ W : Point ℤ, mix n P W=0 ∧ IsCoprime (M:ℤ) (third n P W 3) := by
  classical
  let I := {p // p ∈ M.primeFactors}
  have prime (i : I) := Nat.prime_of_mem_primeFactors i.property
  choose U hU hn using fun i : I => local_good n P i.val (prime i) (h5 i.val i.property) hP hc
  have pp : Set.Pairwise (Finset.univ : Finset I) (fun (i j : I) => Nat.Coprime i.val j.val) := by
    exact fun i _ j _ h => (Nat.coprime_primes (prime i) (prime j)).2 (fun e => h (Subtype.ext e))
  let raw (j : Fin 4) := (Nat.chineseRemainderOfFinset (fun i : I => (U i j).val)
    (fun i : I => i.val) Finset.univ (fun i _ => (prime i).ne_zero) pp).val
  let T : Point ℤ := fun i => raw i
  have red (i : I) : reduce i.val T=U i := by
    let : NeZero i.val := ⟨(prime i).ne_zero⟩
    funext j
    have h := (Nat.chineseRemainderOfFinset (fun i : I => (U i j).val)
      (fun i : I => i.val) Finset.univ (fun i _ => (prime i).ne_zero) pp).property i (Finset.mem_univ i)
    have e := (ZMod.natCast_eq_natCast_iff _ _ i.val).2 h
    simpa [reduce,T,raw] using e
  let W := retract n P S T
  refine ⟨W,retract_mem hs T,?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast]
  apply Nat.coprime_of_dvd
  intro p hp hpM hpD
  let i : I := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpM,hM⟩⟩
  have hred : reduce p W=U i := (reduce_retract p n P S T ((red i).symm ▸ hU i)).trans (red i)
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd (third n P W 3) p).2
    (Int.natAbs_dvd_natAbs.mp (by simpa using hpD))
  apply hn i
  change reduce p (third n P W) 3=0 at he
  rw [reduce_third,hred] at he
  exact he

end ThreeCubesResearch.TangentLifts
