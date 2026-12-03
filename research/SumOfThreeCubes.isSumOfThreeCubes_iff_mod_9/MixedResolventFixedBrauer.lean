import MixedResolventBrauerArithmetic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.NormNum.Prime

/-! Elementary arithmetic for the restriction of the surface Brauer group
to a fixed prime-coordinate fiber. -/
namespace ThreeCubesResearch.MixedResolventFixedBrauer
open MixedResolventSmallPlaces

private theorem positive_sum_bound {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    a+b ≤ a*b+1 := by
  cases a <;> cases b <;> simp_all
  nlinarith

private theorem factor_bound {p : ℕ} {r a b : ℤ} (hp : (p:ℤ) ∣ r)
    (nz : r*a*b ≠ 0) (sum : r+a+b=0) : p*(p-1) ≤ (r*a*b).natAbs := by
  have rr : r≠0 := by rintro rfl; simp at nz
  have aa : a≠0 := by rintro rfl; simp at nz
  have bb : b≠0 := by rintro rfl; simp at nz
  have low : p≤r.natAbs := by simpa using Int.natAbs_le_of_dvd_ne_zero hp rr
  have high : r.natAbs ≤ a.natAbs+b.natAbs := by
    rw [show r= -(a+b) by omega,Int.natAbs_neg]; exact Int.natAbs_add_le _ _
  have mid := positive_sum_bound (Int.natAbs_pos.2 aa) (Int.natAbs_pos.2 bb)
  have other : p-1≤a.natAbs*b.natAbs := by omega
  simpa [Int.natAbs_mul,mul_assoc] using Nat.mul_le_mul low other

/-- A large prime dividing a nonzero product on the split plane prevents
any integral representation, before the m-dependent lattice is imposed. -/
theorem prime_bound {p : ℕ} (hp : p.Prime) {D b c : ℤ} (nz : D≠0)
    (eq : b*c*(b+c)=D) (div : (p:ℤ)∣D) : p*(p-1) ≤ D.natAbs := by
  have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
  rw [←eq] at div nz ⊢
  rcases pp.dvd_or_dvd div with h|h
  · rcases pp.dvd_or_dvd h with h|h
    · simpa only [Int.natAbs_mul,Int.natAbs_neg] using factor_bound (a:=c) (b:= -(b+c)) h
        (by rw [mul_neg]; exact neg_ne_zero.mpr nz) (by ring)
    · simpa only [Int.natAbs_mul,Int.natAbs_neg,mul_comm,mul_left_comm,mul_assoc] using
        factor_bound (a:=b) (b:= -(b+c)) h
          (by rw [mul_neg,mul_comm c b]; exact neg_ne_zero.mpr nz) (by ring)
  · simpa [Int.natAbs_mul,mul_comm,mul_left_comm,mul_assoc] using
      factor_bound (a:= -b) (b:= -c) h
        (by simpa [mul_comm,mul_left_comm,mul_assoc] using nz) (by ring)

theorem no_pair_24410 (b c : ℤ) : b*c*(b+c) ≠ 24410 := by
  intro e
  have h := prime_bound (p:=2441) (by norm_num1) (by decide) e (by decide)
  norm_num at h

/-- This fixed prime fiber passes the surface signature test on paper but
has no integral solution at the original level. -/
theorem no_integral_at_21_minus_29 (u k : ℤ) : f (-29) u k ≠ 21 := by
  intro h
  apply no_pair_24410 (u-(-29)*k) (u+2*(-29)*k)
  unfold f at h
  linear_combination h

abbrev Row := ℕ × ℕ × ℕ × ℕ

def smallMask (p : ℕ) : List ℕ :=
  if p=5 then [0,1,2] else if p=7 ∨ p=13 then [3] else [0,1,2,3]

def signature (p a b : ℕ) : ℕ :=
  let c := (2*a+p-b)%p
  (if (a*b)^((p-1)/2)%p=1 then 0 else 2) +
    (if (a*c)^((p-1)/2)%p=1 then 0 else 1)

def level (p a b : ℕ) : Bool :=
  (2*a*b*((2*a+p-b)%p)+1)%p == 0

def finiteRows : List Row :=
  [(5,0,3,3),(5,1,1,4),(5,2,1,3),
   (7,3,3,2),
   (11,0,3,3),(11,1,6,8),(11,2,6,4),(11,3,9,8),
   (13,3,2,1),
   (17,0,2,2),(17,1,7,10),(17,2,7,4),(17,3,13,12),
   (19,0,4,1),(19,1,2,18),(19,2,2,5),(19,3,1,8),
   (23,0,7,17),(23,1,1,18),(23,2,1,7),(23,3,5,2),
   (29,0,10,10),(29,1,1,5),(29,2,1,26),(29,3,15,6),
   (31,0,6,13),(31,1,4,16),(31,2,4,23),(31,3,3,1),
   (37,0,6,18),(37,1,3,25),(37,2,3,18),(37,3,18,10),
   (41,0,8,8),(41,1,3,7),(41,2,3,40),(41,3,5,17),
   (43,0,4,4),(43,1,2,33),(43,2,2,14),(43,3,1,19),
   (47,0,11,29),(47,1,1,6),(47,2,1,43),(47,3,15,14),
   (53,0,2,18),(53,1,1,10),(53,2,1,45),(53,3,30,16),
   (59,0,3,17),(59,1,2,47),(59,2,2,16),(59,3,9,33),
   (61,0,23,6),(61,1,3,14),(61,2,3,53),(61,3,7,1),
   (67,0,1,14),(67,1,2,52),(67,2,2,19),(67,3,10,41),
   (71,0,21,47),(71,1,1,27),(71,2,1,46),(71,3,14,10),
   (73,0,36,8),(73,1,7,20),(73,2,7,67),(73,3,1,30),
   (79,0,24,53),(79,1,4,46),(79,2,4,41),(79,3,12,1)]

theorem small_solutions : finiteRows.all (fun (p,s,a,b) =>
    level p a b && signature p a b == s) = true := by decide

theorem all_small_signatures : ∀ p : Fin 83, 5≤p.val → p.val.Prime →
    (smallMask p.val).all (fun s =>
      finiteRows.any (fun (q,w,_,_) => q == p.val && w == s)) = true := by decide +kernel

theorem exceptional_only : [5,7,13].all (fun p => (List.range p).all (fun a =>
    (List.range p).all (fun b => !level p a b || (smallMask p).contains (signature p a b)))) = true := by
  decide

/-- Finite character obstruction at the ramified prime coordinate 29.
The unique unit parameter has 4th power 25 after multiplying by two. -/
theorem field29 : ∀ u : ZMod 29, 2*u^3=21 → (2*u)^4=25 := by decide +kernel

private theorem fourth_small {a : ℕ} (ha : a∣10) :
    (a : ZMod 29)^4≠25 ∧ ((2441*a:ℕ):ZMod 29)^4≠25 := by
  have H : ∀ j : Fin 11, j.val∣10 →
      (j.val : ZMod 29)^4≠25 ∧ ((2441*j.val:ℕ):ZMod 29)^4≠25 := by decide +kernel
  exact H ⟨a,by have := Nat.le_of_dvd (by decide : 0<10) ha; omega⟩ ha

private theorem fourth_abs {a : ℕ} (ha : a∣24410) : (a : ZMod 29)^4 ≠ 25 := by
  obtain ⟨d,hd⟩ := ha
  have p : Nat.Prime 2441 := by norm_num1
  have split := p.dvd_mul.mp (show 2441∣a*d by rw [←hd]; decide)
  rcases split with h|h
  · obtain ⟨s,hs⟩ := h
    subst a
    have h : 10 = s*d := by rw [mul_assoc] at hd; omega
    exact (fourth_small (show s∣10 from ⟨d,h⟩)).2
  · obtain ⟨s,hs⟩ := h
    subst d
    have h : 10 = a*s := by rw [mul_left_comm] at hd; omega
    exact (fourth_small (show a∣10 from ⟨s,h⟩)).1

theorem divisor_character {t : ℤ} (ht : t∣24410) : (t:ZMod 29)^4 ≠ 25 := by
  have hh : t.natAbs∣24410 := Int.natAbs_dvd_natAbs.mpr ht
  have res := fourth_abs hh
  rcases Int.natAbs_eq t with eq|eq
  · nth_rw 1 [eq]
    simpa using res
  · nth_rw 1 [eq]
    push_cast
    rw [show ∀ x : ZMod 29, (-x)^4=x^4 by intro x; ring]
    simpa using res

/-- An entry used here has 2-valuation at most three. -/
def lowTwo (z : ℕ) : ℕ :=
  if z%8=0 then 3 else if z%4=0 then 2 else if z%2=0 then 1 else 0

def oneSign (x y : ℕ) : ℕ :=
  let a := lowTwo x
  let b := lowTwo y
  let u := x/2^a
  let v := y/2^b
  (((u-1)/2)*((v-1)/2)+a*((v*v-1)/8)+b*((u*u-1)/8))%2

def dyadicSystems : List (ℕ × ℕ × Bool × List ℕ) :=
  [(3,1,false,[0,1,2,3]),(7,1,false,[0,1,2,3]),(5,2,false,[3]),
   (4,1,true,[0]),(12,1,true,[0,3]),(20,1,true,[0]),(28,1,true,[0,3]),
   (8,2,true,[1,2]),(24,2,true,[0,3]),(40,2,true,[1,2]),(56,2,true,[0,3])]

def trialAtTwo (x d : ℕ) (oddFactors : Bool) (bit b c : ℕ) : Bool :=
  let s := b+c
  (b*c*s)%(2^(d+1)) == 2^d && (!oddFactors || (b%2 == 1 && c%2 == 1)) &&
    2*oneSign x (2*s*b)+oneSign x (2*s*c) == bit

/-- At depths one and two all nonzero factor valuations sum to at most
two. Hence residues of b,c modulo 32 determine their valuations and unit
parts modulo eight. The input slot has valuation at most three. -/
theorem dyadic_signatures : dyadicSystems.all (fun (x,d,e,mask) => (List.range 4).all (fun s =>
    mask.contains s == (List.range 32).any (fun b => (List.range 32).any (trialAtTwo x d e s b)))) = true := by
  decide +kernel

#print axioms dyadic_signatures

#print axioms field29
#print axioms divisor_character
#print axioms prime_bound
#print axioms no_integral_at_21_minus_29
#print axioms small_solutions
#print axioms all_small_signatures
#print axioms exceptional_only
end ThreeCubesResearch.MixedResolventFixedBrauer
