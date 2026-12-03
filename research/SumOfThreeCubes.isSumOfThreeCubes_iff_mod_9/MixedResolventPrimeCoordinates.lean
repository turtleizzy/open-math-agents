import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Dirichlet primes for the fixed integral coordinate in a split-resolvent
slice. The single progression controls the residue at seven and, for an
odd target, the exact two-adic depth of the difference of cubes. -/
namespace ThreeCubesResearch.MixedResolventPrimeCoordinates

def sigma (n : ℤ) : ℤ := if n%9=3 then 1 else -1

private def coefficient (n : ℤ) : ℤ := if n%2=1 then -sigma n else 2*sigma n

structure Coordinate (n : ℤ) (B q : ℕ) (m : ℤ) : Prop where
  prime : q.Prime
  gt : max (max 7 n.natAbs) B < q
  inert : q%3=2
  sign3 : (m:ZMod 3)=(sigma n:ZMod 3)
  odd_case : Odd n → m= -(sigma n)*(q:ℤ) ∧ Odd m ∧ ((q:ℤ)^3+sigma n*n)%16=8
  even_case : Even n → m=2*(sigma n)*(q:ℤ) ∧ ∃ t : ℤ, m=2*t ∧ Odd t
  seven : (n-m^3 : ZMod 7)≠0 ∧ (n-m^3 : ZMod 7)≠3 ∧ (n-m^3 : ZMod 7)≠ -3
  prime_of_dvd : ∀ p : ℕ, p.Prime → 5≤p → (p:ℤ)∣m → p=q
  not_dvd : ¬(q:ℤ)∣n

private theorem class7 : ∀ N C : ZMod 7, C≠0 → ∃ v : ZMod 7, v.val≠0 ∧
    N-(C*v)^3≠0 ∧ N-(C*v)^3≠3 ∧ N-(C*v)^3≠ -3 := by decide +kernel

private theorem class16 : ∀ x : ZMod 16, ∃ u : ZMod 16,
    u.val%2=1 ∧ (x.val%2=1 → u^3+x=8) := by decide +kernel

private def crt (u v : ℕ) : ℕ := 273*u+288*v+224

/-- The idempotents 273 and 288 select respectively the residues at
16 and 7; the last summand selects residue 2 at 3. -/
private theorem crt_table : ∀ (u : ZMod 16) (v : ZMod 7), u.val%2=1 → v.val≠0 →
    (crt u.val v.val).Coprime 336 ∧ crt u.val v.val%3=2 ∧
    crt u.val v.val%7=v.val ∧ crt u.val v.val%16=u.val := by
  unfold crt
  decide +kernel

private theorem sign_options (n : ℤ) : sigma n=1 ∨ sigma n= -1 := by
  unfold sigma
  split <;> simp

private theorem coeff_options (n : ℤ) : coefficient n=1 ∨ coefficient n= -1 ∨
    coefficient n=2 ∨ coefficient n= -2 := by
  rcases sign_options n with h|h <;> unfold coefficient <;> split <;> simp [h]

private theorem coeff_mod3 (n : ℤ) : (coefficient n : ZMod 3) = -(sigma n : ZMod 3) := by
  unfold coefficient
  split
  · push_cast; rfl
  · push_cast; rw [show (2:ZMod 3)= -1 by decide];ring

theorem exists_coordinate (n : ℤ) (B : ℕ) (hard : n%9=3 ∨ n%9=6) :
    ∃ (q : ℕ) (m : ℤ), Coordinate n B q m := by
  let c := coefficient n
  let x : ZMod 16 := ((sigma n*n : ℤ) : ZMod 16)
  have c7 : (c:ZMod 7)≠0 := by
    rcases coeff_options n with h|h|h|h <;> dsimp [c] <;> rw [h] <;> decide
  obtain ⟨u,uo,ux⟩ := class16 x
  obtain ⟨v,vn,v0,vp,vm⟩ := class7 n c c7
  obtain ⟨hc,c3,cv,cu⟩ := crt_table u v uo vn
  obtain ⟨q,gt,prime,con⟩ := Nat.forall_exists_prime_gt_and_modEq (max (max 7 n.natAbs) B)
    (q:=336) (by decide) hc
  have r3 := con.of_dvd (by decide : 3∣336)
  have r7 := con.of_dvd (by decide : 7∣336)
  have r16 := con.of_dvd (by decide : 16∣336)
  have q3 : q%3=2 := Eq.trans r3 c3
  have q7 : (q:ZMod 7)=v := by
    have h : q%7=v.val := Eq.trans r7 cv
    simpa using (ZMod.natCast_eq_natCast_iff' q v.val 7).2
      (h.trans (Nat.mod_eq_of_lt v.val_lt).symm)
  have q16 : (q:ZMod 16)=u := by
    have h : q%16=u.val := Eq.trans r16 cu
    simpa using (ZMod.natCast_eq_natCast_iff' q u.val 16).2
      (h.trans (Nat.mod_eq_of_lt u.val_lt).symm)
  have sq3 : (q:ZMod 3)= -1 := by
    calc
      _ = ((2:ℕ):ZMod 3) := (ZMod.natCast_eq_natCast_iff' ..).2 q3
      _ = _ := by decide
  have bound : max 7 n.natAbs < q := lt_of_le_of_lt (le_max_left _ _) gt
  have qgt : 7<q := lt_of_le_of_lt (le_max_left _ _) bound
  have qsize : n.natAbs<q := lt_of_le_of_lt (le_max_right _ _) bound
  have qo : Odd (q:ℤ) := by exact_mod_cast prime.odd_of_ne_two (by omega)
  have so : Odd (sigma n) := by
    rcases sign_options n with h|h <;> rw [h] <;> decide
  refine ⟨q,c*q,⟨prime,gt,q3,?_,?_,?_,?_,?_,?_⟩⟩
  · push_cast
    rw [show (c:ZMod 3)= _ from coeff_mod3 n,sq3]
    ring
  · intro no
    have H : c= -sigma n := if_pos (Int.odd_iff.mp no)
    refine ⟨by rw [H],by rw [H];exact so.neg.mul qo,?_⟩
    have oddprod := Int.odd_iff.mp (so.mul no)
    have vx := ZMod.val_intCast (n:=16) (sigma n*n)
    have hx : x.val%2=1 := by dsimp [x];omega
    have eqv : (((q:ℤ)^3+sigma n*n:ℤ):ZMod 16)=((8:ℤ):ZMod 16) := by
      push_cast
      rw [q16]
      simpa [x] using ux hx
    exact (ZMod.intCast_eq_intCast_iff' _ 8 16).1 eqv
  · intro ne
    have H : c=2*sigma n := if_neg (by have := Int.even_iff.mp ne; omega)
    exact ⟨by rw [H],sigma n*q,by rw [H];ring,so.mul qo⟩
  · push_cast
    simpa only [q7] using And.intro v0 (And.intro vp vm)
  · intro p hp h5 hdiv
    have cp : ¬(p:ℤ)∣c := by
      intro h
      rcases coeff_options n with h'|h'|h'|h' <;> change (p:ℤ)∣coefficient n at h <;>
        rw [h'] at h <;>
        have hh := Int.natAbs_le_of_dvd_ne_zero h (by decide) <;> norm_num at hh <;> omega
    have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hd : (p:ℤ)∣(q:ℤ) := (pp.dvd_or_dvd hdiv).resolve_left cp
    have pq : p∣q := by exact_mod_cast hd
    exact ((Nat.dvd_prime prime).mp pq).resolve_left (by omega)
  · intro h
    have nz : n≠0 := by intro e;subst n;norm_num at hard
    have H := Int.natAbs_le_of_dvd_ne_zero h nz
    simpa using (not_le_of_gt qsize) (by simpa using H)

end ThreeCubesResearch.MixedResolventPrimeCoordinates
