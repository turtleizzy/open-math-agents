import CommonCubeTwistPatterns
import DyadicMatchingPairs
import FiniteCubicPointColors
import CloseChordContent

/-! On a common unrepresented twist, actual prime-denominator witnesses
give equal-sum pairs with a growing common divisor in their raw chords. -/
noncomputable section
namespace ThreeCubesResearch.MatchedPrimeChords
open Finset Filter SumOfThreeCubes GreedyCubeTwists HarmonicFailureWindows
  DyadicMatchingPairs PrimeDenominatorForms CubicPath
open scoped Classical Topology

def point (X : ℕ → Fin 3 → ℤ) (p : ℕ) : Point ℤ := ![X p 0,X p 1,X p 2,p]

theorem at_scale {E : ℕ → Prop} {B j h l : ℕ} (bp : 0<B) (hp : 0<h) (lp : l.Prime) (l3 : 3<l)
    (dense : 2^j≤B*(j+1)*(window E j).card)
    (room : 384*h*l^2*(B*(j+1))^2≤2^j) (m : ℤ) (X : ℕ → Fin 3 → ℤ)
    (on : ∀p∈window E j,On m (point X p)) :
    Nonempty (Match (window E j) (384*h*l^2*(B*(j+1))^2) h (fun p r =>
       (∀i : Fin 3,(l:ℤ)∣(r:ℤ)*X p i-(p:ℤ)*X r i) ∧
       ∀i : Fin 4,(l:ℤ)^3∣chord m (point X p) (point X r) i)) := by
  let D := B*(j+1)
  let M := 3*l^2
  have dp : 0<D := Nat.mul_pos bp (Nat.zero_lt_succ _)
  have mp : 0<M := by dsimp [M];have h := lp.pos;positivity
  have size : 128*h*M*D^2=384*h*l^2*(B*(j+1))^2 := by dsimp [M,D];ring
  have small : l≤2^j := le_trans (b:=384*h*l^2*D^2) (by
    calc l ≤ l^2 := Nat.le_self_pow (by decide) _
         _ ≤ 384*h*l^2 := Nat.le_mul_of_pos_left _ (by positivity)
         _ ≤ 384*h*l^2*D^2 := Nat.le_mul_of_pos_right _ (pow_pos dp _)) room
  have away (p) (ha : p∈window E j) : IsCoprime (l:ℤ) (p:ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes lp (mem_window.mp ha).2.2.1).mpr
      (small.trans_lt (mem_window.mp ha).1).ne)
  have unit (p) (ha : p∈window E j) : (p:ZMod l)≠0 := by
    intro z
    obtain one|same := (Nat.dvd_prime (mem_window.mp ha).2.2.1).mp ((ZMod.natCast_eq_zero_iff ..).mp z)
    · exact lp.ne_one one
    · exact (small.trans_lt (mem_window.mp ha).1).ne same
  obtain ⟨f,color⟩ := FiniteCubicPointColors.color lp m (window E j) X unit (fun p hp => on p hp)
  obtain ⟨pat⟩ := DyadicMatchingPairs.at_window E dp mp hp dense f (size ▸ room)
  refine ⟨⟨pat.start,pat.sum,pat.pairs,pat.count,?_,pat.separate⟩⟩
  intro t ht
  obtain ⟨sub,card,same,box,good⟩ := pat.data t ht
  refine ⟨sub,card,same,fun p hp => size ▸ box p hp,?_⟩
  intro p pt r rt
  have close := color p (sub pt) r (sub rt) (good p pt r rt)
  have cop3 : IsCoprime (l:ℤ) 3 := by
    exact_mod_cast (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes lp Nat.prime_three).mpr l3.ne'))
  have cP := away p (sub pt)
  have cR := away r (sub rt)
  have cc : IsCoprime (l:ℤ) (3*((point X p) 3)^2*((point X r) 3)^2) :=
    (cop3.mul_right cP.pow_right).mul_right cR.pow_right
  refine ⟨close,CloseChordContent.cubic (on p (sub pt)) (on r (sub rt)) cc ?_⟩
  intro i
  fin_cases i
  · exact close 0
  · exact close 1
  · exact close 2
  · simp [CloseChordContent.cross,mul_comm]

theorem windows (n : ℤ) (adm : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (no : ¬IsSumOfThreeCubes n) (K : ℕ) :
    ∃(E : ℕ → Prop) (B : ℕ),0<B ∧ ∀L : ℕ,∃j q : ℕ,L≤j ∧ 0<q ∧ Squarefree q ∧
      ¬Rep n q ∧ (∀r : ℕ,r.Prime → r∣q → K<r ∧ r≤2^(j+1)) ∧
      2^j≤B*(j+1)*(window E j).card ∧
      (∀p∈window E j,q.Coprime p ∧ Rep n (p*q)) ∧
      ∃ X : ℕ → Fin 3 → ℤ, (∀p∈window E j,On ((q:ℤ)^3*n) (point X p)) ∧
      ∀h l : ℕ,0<h → l.Prime → 3<l → 384*h*l^2*(B*(j+1))^2≤2^j →
        Nonempty (Match (window E j) (384*h*l^2*(B*(j+1))^2) h (fun p r =>
          (∀i : Fin 3,(l:ℤ)∣(r:ℤ)*X p i-(p:ℤ)*X r i) ∧
          ∀i : Fin 4,(l:ℤ)^3∣chord ((q:ℤ)^3*n) (point X p) (point X r) i)) := by
  obtain ⟨a,b,c,d,_,_,_,all⟩ := CommonCubeTwistPatterns.density n adm no
  obtain ⟨δ,positive,lower⟩ := all K
  let E (p : ℕ) := DegreeOnePrimeEuler.HasRoot a b c d p ∧ Rejected n K p
  obtain ⟨B,bp,win⟩ := dense_windows positive lower
  refine ⟨E,B,bp,?_⟩
  intro L
  obtain ⟨j,jl,dense⟩ := win L
  let q := den n K (2^(j+1)+1)
  obtain ⟨pos,sq,_,_,absent,rough,atp⟩ := GreedyCubeTwists.common no K (2^(j+1))
  have allp (p) (hp : p∈window E j) : q.Coprime p ∧ Rep n (p*q) :=
    atp p (mem_window.mp hp).2.1 (mem_window.mp hp).2.2.2.2
  have ex (p : ℕ) (belong : p∈window E j) :
      ∃v : Fin 3 → ℤ,v 0^3+v 1^3+v 2^3=(q:ℤ)^3*n*(p:ℤ)^3 := by
    obtain ⟨x,y,z,e⟩ := (allp p belong).2
    refine ⟨![x,y,z],?_⟩
    change x^3+y^3+z^3=_
    push_cast at e
    linear_combination -e
  choose v hv using ex
  let X (p : ℕ) : Fin 3 → ℤ := if hp : p∈window E j then v p hp else 0
  have hx (p) (hp : p∈window E j) : On ((q:ℤ)^3*n) (point X p) := by
    simpa [X,hp,point,On] using hv p hp
  refine ⟨j,q,jl,pos,sq,absent,rough,dense,allp,X,hx,?_⟩
  intro h l hp lp l3 room
  exact at_scale bp hp lp l3 dense room _ X hx

#print axioms windows
end ThreeCubesResearch.MatchedPrimeChords
