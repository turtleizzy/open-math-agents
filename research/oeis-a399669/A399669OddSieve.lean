import PrimeBitmap
import Mathlib.NumberTheory.PrimeCounting

/-! Segmented bit sieving for the odd integers. Coordinate i represents 2i+1.
Each odd divisor contributes a short geometric progression inside the given
block. A precomputed divisor-coordinate list can be shared between blocks. -/
namespace A399669.OddSieve
open GoldbachFinite

def offset (lo r p : ℕ) := (r+p-lo%p)%p

private lemma offset_correct {p : ℕ} (hp : 0<p) (lo r : ℕ) : lo+offset lo r p ≡ r [MOD p] := by
  have he : lo%p+(r+p-lo%p)=r+p := by have := Nat.mod_lt lo hp;omega
  apply (((Nat.mod_modEq lo p).symm.add (Nat.mod_modEq (r+p-lo%p) p))).trans
  rw [he]
  exact Nat.add_mod_right r p

private lemma offset_le_dvd {p : ℕ} (hp : 0<p) (lo r j : ℕ) :
    offset lo r p≤j ∧ p∣j-offset lo r p ↔ lo+j≡r [MOD p] := by
  let o := offset lo r p
  have ho : lo+o≡r [MOD p] := offset_correct hp lo r
  constructor
  · rintro ⟨hle,hd⟩
    exact (((Nat.modEq_iff_dvd' hle).2 hd).add_left lo).symm.trans ho
  · intro h
    have he : o≡j [MOD p] := Nat.ModEq.add_left_cancel' lo (ho.trans h.symm)
    have ho' : o<p := Nat.mod_lt _ hp
    have hmod : o=j%p := (Nat.mod_eq_of_lt ho').symm.trans he
    have hle : o≤j := hmod ▸ Nat.mod_le j p
    exact ⟨hle,(Nat.modEq_iff_dvd' hle).1 he⟩

def rowAll (lo len d : ℕ) :=
  let p := 2*d+1
  GoldbachFinite.spread p ((len/p).log2+1) <<< offset lo d p

private lemma rowAll_spec (lo len d j : ℕ) (hj : j<len) :
    (rowAll lo len d).testBit j=true ↔ lo+j ≡ d [MOD 2*d+1] := by
  let p := 2*d+1
  have hp : 0<p := by dsimp [p];omega
  have hbound : len<p*2^((len/p).log2+1) := by
    have hlt := (Nat.div_lt_iff_lt_mul hp).1 (Nat.lt_log2_self (n:=len/p))
    simpa only [Nat.mul_comm] using hlt
  have he := offset_le_dvd hp lo d j
  change (spread p ((len/p).log2+1) <<< offset lo d p).testBit j=true ↔ _
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,spread_spec hp]
  change (offset lo d p≤j ∧ p∣j-offset lo d p ∧ j-offset lo d p<p*2^((len/p).log2+1)) ↔ _
  exact ⟨fun h => he.1 ⟨h.1,h.2.1⟩,fun h => ⟨(he.2 h).1,(he.2 h).2,by omega⟩⟩

/-- Clear the unique bit representing the divisor itself, if it is present. -/
def compositeRow (lo len d : ℕ) :=
  if lo≤d then rowAll lo len d ^^^ 2^(d-lo) else rowAll lo len d

private theorem odd_divides (i d : ℕ) : (2*d+1)∣(2*i+1) ↔ i≡d [MOD 2*d+1] := by
  let p := 2*d+1
  have hc : p.Coprime 2 := Nat.coprime_two_right.2 ⟨d,rfl⟩
  have hp : 0<p := by dsimp [p];omega
  have hself : 2*d+1 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 (dvd_refl _)
  constructor
  · intro h
    have h' : 2*i ≡ 2*d [MOD p] := Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.2 h).trans hself.symm)
    simpa [hc.gcd_eq_one] using h'.cancel_left_div_gcd hp
  · intro h
    exact Nat.modEq_zero_iff_dvd.1 (((h.mul_left 2).add_right 1).trans hself)

theorem compositeRow_spec (lo len d j : ℕ) (hj : j<len) :
    (compositeRow lo len d).testBit j=true ↔ (2*d+1)∣(2*(lo+j)+1) ∧ lo+j≠d := by
  rw [odd_divides]
  by_cases hl : lo≤d
  · rw [compositeRow,if_pos hl,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases he : d-lo=j
    · have hn : lo+j=d := by omega
      have hr : (rowAll lo len d).testBit j=true := (rowAll_spec lo len d j hj).2 (hn ▸ Nat.ModEq.rfl)
      simp [he,hn,hr]
    · simp [he,rowAll_spec lo len d j hj,show lo+j≠d by omega]
  · simp [compositeRow,hl,rowAll_spec lo len d j hj,show lo+j≠d by omega]

def compositeList (lo len : ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => compositeRow lo len d ||| compositeList lo len ds

private theorem compositeList_spec (lo len j : ℕ) (hj : j<len) (ds : List ℕ) :
    (compositeList lo len ds).testBit j=true ↔ ∃ d∈ds, (2*d+1)∣(2*(lo+j)+1) ∧ lo+j≠d := by
  induction ds with
  | nil => simp [compositeList]
  | cons d ds ih => simp [compositeList,Nat.testBit_or,compositeRow_spec lo len d j hj,ih]

/-- A length-len odd-prime mask using a supplied list of divisor coordinates. -/
def primeMaskFrom (lo len : ℕ) (ds : List ℕ) :=
  let c := compositeList lo len ds ||| (if lo=0 then 1 else 0)
  (2^len-1) ^^^ (c % 2^len)

theorem primeMaskFrom_spec {lo len j : ℕ} (hj : j<len) (ds : List ℕ)
    (hpos : ∀d∈ds,0<d) (hcover : ∀ d, (2*d+1).Prime → 2*d+1≤(2*(lo+len)+1).sqrt → d∈ds) :
    (primeMaskFrom lo len ds).testBit j=true ↔ (2*(lo+j)+1).Prime := by
  let n := 2*(lo+j)+1
  have hn : 0<n := by dsimp [n];omega
  have h1 : (primeMaskFrom lo len ds).testBit j=true ↔ lo+j≠0 ∧
      ¬∃ d∈ds, (2*d+1)∣n ∧ lo+j≠d := by
    have hf : ((if lo=0 then 1 else 0 : ℕ).testBit j=true) ↔ lo+j=0 := by
      split_ifs with hh
      · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
        omega
      · simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff]
        omega
    dsimp only [n]
    rw [←compositeList_spec lo len j hj ds,ne_eq,←hf]
    simp only [primeMaskFrom,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow,hj,
      decide_true,Bool.true_and,Bool.true_xor,Nat.testBit_or]
    cases (compositeList lo len ds).testBit j <;> cases (if lo=0 then 1 else 0 : ℕ).testBit j <;> decide
  rw [h1]
  constructor
  · rintro ⟨hnot,h⟩
    apply Nat.prime_def_le_sqrt.2 ⟨by dsimp [n] at *;omega,?_⟩
    intro m hm hms hmd
    let p := m.minFac
    have hprime : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ n := (Nat.minFac_dvd m).trans hmd
    have hle : p≤n.sqrt := (Nat.le_of_dvd (by omega) (Nat.minFac_dvd m)).trans hms
    have hlt : p<n := hle.trans_lt (Nat.sqrt_lt_self (by dsimp [n];omega))
    have hodd : Odd p := hprime.odd_of_ne_two (fun he => by
      have : 2∣n := by rwa [he] at hpd
      change 2∣2*(lo+j)+1 at this
      omega)
    obtain ⟨d,hd⟩ := hodd
    have hlim : n.sqrt≤(2*(lo+len)+1).sqrt := Nat.sqrt_le_sqrt (by dsimp [n];omega)
    rw [hd] at hprime hpd hle hlt
    exact h ⟨d,hcover d hprime (hle.trans hlim),hpd,by dsimp [n] at hlt;omega⟩
  · intro hp
    have hn2 := hp.two_le
    refine ⟨by omega,?_⟩
    rintro ⟨d,hd,hdiv,hn'⟩
    have := hpos d hd
    rcases (Nat.dvd_prime hp).1 hdiv with he|he <;> omega

/-- Precomputation up to a common prime divisor bound, using the small sieve. -/
def divisorCoords (bound : ℕ) : List ℕ :=
  (List.range ((bound+1)/2)).filter fun d => decide (0<d) &&
    GoldbachFinite.primeTest (GoldbachFinite.sieve bound) (2*d+1)

theorem mem_divisorCoords (b d : ℕ) :
    d∈divisorCoords b ↔ 0<d ∧ 2*d+1≤b ∧ (2*d+1).Prime := by
  simp only [divisorCoords,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hd,hpos,hp⟩
    have hle : 2*d+1≤b := by omega
    exact ⟨hpos,hle,(GoldbachFinite.prime_test_spec hle).1 hp⟩
  · rintro ⟨hpos,hle,hp⟩
    exact ⟨by omega,hpos,(GoldbachFinite.prime_test_spec hle).2 hp⟩

theorem primeMaskFrom_common {lo len j b : ℕ} (hj : j<len) (hb : (2*(lo+len)+1).sqrt≤b) :
    (primeMaskFrom lo len (divisorCoords b)).testBit j=true ↔ (2*(lo+j)+1).Prime := by
  apply primeMaskFrom_spec hj _ (fun d hd => (mem_divisorCoords b d).1 hd |>.1)
  intro d hp hle
  apply (mem_divisorCoords b d).2
  exact ⟨by have := hp.two_le;omega,hle.trans hb,hp⟩

def primeMask (lo len : ℕ) := primeMaskFrom lo len (divisorCoords (2*(lo+len)+1).sqrt)

theorem primeMask_spec {lo len j : ℕ} (hj : j<len) :
    (primeMask lo len).testBit j=true ↔ (2*(lo+j)+1).Prime :=
  primeMaskFrom_common hj le_rfl

end A399669.OddSieve
#print axioms A399669.OddSieve.primeMaskFrom_common
#print axioms A399669.OddSieve.primeMask_spec
