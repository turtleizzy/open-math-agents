import CycledTangentOldDenominators

/-! All old prime powers disappear at both rational endpoints of an actual
line through an all-unit source with denominator prime to the level and six. -/
namespace ThreeCubesResearch.CycledTangentOldDenominators
open CubicPath TangentPencil

def productDen {R : Type*} [CommRing R] (n a b c d t : R) : R :=
  let B := companion n a b c d t
  B 3*chord n (point a b c d) B 3

private theorem cast_product (p : ℕ) (n a b c d t : ℤ) :
    ((productDen n a b c d t:ℤ):ZMod p) =
    productDen (n:ZMod p) a b c d t := by
  simp [productDen,companion,cyclePoint,third,mix,point,surface,direction,chord]

private theorem reduced_source {n a b c d : ℤ} (h : On n (point a b c d))
    (p : ℕ) (hd : (d:ZMod p)=0) : (a:ZMod p)^3+(b:ZMod p)^3+(c:ZMod p)^3=0 := by
  change a^3+b^3+c^3=n*d^3 at h
  simpa [hd] using congrArg (Int.castRingHom (ZMod p)) h

private theorem local_choice {n a b c d : ℤ} (p : ℕ) [Fact p.Prime]
    (hd : (d:ZMod p)=0) (hu : IsCoprime d (6*n*a*b*c)) (h : On n (point a b c d)) :
    ∃ t : ZMod p, productDen (n:ZMod p) a b c 0 t≠0 := by
  obtain ⟨u,v,uv⟩ := hu
  have vu : (v:ZMod p)*(6*(n:ZMod p)*a*b*c)=1 := by
    simpa [hd] using congrArg (Int.castRingHom (ZMod p)) uv
  have units : ((2:ZMod p)*3*(n:ZMod p)*a*b*c)≠0 := by
    intro bad
    have : (6*(n:ZMod p)*a*b*c)=0 := by linear_combination bad
    rw [this,mul_zero] at vu
    exact zero_ne_one vu
  simp only [mul_ne_zero_iff] at units
  obtain ⟨⟨⟨⟨⟨h2,h3⟩,hn⟩,ha⟩,hb⟩,hc⟩ := units
  obtain ⟨t,_,hd1,hd2⟩ := choose_sign h2 h3 hn ha hb hc (reduced_source h p hd)
  exact ⟨t,mul_ne_zero hd1 hd2⟩

theorem simultaneous {n a b c d : ℤ} (hd : d≠0) (hu : IsCoprime d (6*n*a*b*c))
    (source : On n (point a b c d)) : ∃ r : ℤ, ∀ j : ℤ,
    let t := r+d*j
    let B := companion n a b c d t
    let C := chord n (point a b c d) B
    On n B ∧ On n C ∧ IsCoprime d (B 3*C 3) := by
  classical
  let S := {p // p ∈ d.natAbs.primeFactors}
  have prime (i : S) := Nat.prime_of_mem_primeFactors i.property
  have dz (i : S) : (d:ZMod i.val)=0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2
    apply Int.natAbs_dvd_natAbs.mp
    simpa using Nat.dvd_of_mem_primeFactors i.property
  have available (i : S) : ∃ t : ZMod i.val, productDen (n:ZMod i.val) a b c 0 t≠0 := by
    let : Fact i.val.Prime := ⟨prime i⟩
    exact local_choice i.val (dz i) hu source
  choose v hv using available
  have pair : Set.Pairwise (Finset.univ : Finset S) (fun (i j : S) => Nat.Coprime i.val j.val) :=
    fun i _ j _ ne => (Nat.coprime_primes (prime i) (prime j)).2 (fun e => ne (Subtype.ext e))
  obtain ⟨r,hr⟩ := Nat.chineseRemainderOfFinset (fun i : S => (v i).val) (fun i => i.val)
    Finset.univ (fun i _ => (prime i).ne_zero) pair
  refine ⟨r,?_⟩
  intro j
  let t : ℤ := r+d*j
  obtain ⟨onB,onC⟩ := points_on (t:=t) source
  refine ⟨onB,onC,?_⟩
  change IsCoprime d (productDen n a b c d t)
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def]
  apply Nat.coprime_of_dvd
  intro p hp hpd hpp
  let i : S := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpd,Int.natAbs_ne_zero.mpr hd⟩⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have rr : (r:ZMod p)=v i := by
    have m : r≡(v i).val [MOD p] := hr i (Finset.mem_univ i)
    exact ((ZMod.natCast_eq_natCast_iff ..).2 m).trans (ZMod.natCast_zmod_val (v i))
  have dzp : (d:ZMod p)=0 := dz i
  have tt : (t:ZMod p)=v i := by dsimp [t]; push_cast; rw [rr,dzp]; ring
  have zero : ((productDen n a b c d t:ℤ):ZMod p)=0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2
    exact Int.natAbs_dvd_natAbs.mp (by simpa using hpp)
  rw [cast_product,dzp,tt] at zero
  exact hv i zero

#print axioms simultaneous
end ThreeCubesResearch.CycledTangentOldDenominators
