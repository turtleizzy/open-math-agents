import MatchedPrimeChords
import FinitePrimeChords
import SquareRootChordModuli

/-! Equal-sum prime pairs giving finite ordinary chords at a growing modulus,
and the separation inequality for their actual homogeneous coordinates. -/
noncomputable section
namespace ThreeCubesResearch.MatchedChordSeparation
open CubicPath SumOfThreeCubes CubeDescentFamily SecantRepulsion MatchedPrimeChords
  HarmonicFailureWindows DyadicMatchingPairs GreedyCubeTwists Filter

def R (m : ℤ) (X : ℕ → Vector) (p r : ℕ) := chord m (point X p) (point X r)

theorem at_pair {m : ℤ} {p r l : ℕ} {X : ℕ → Vector}
    (no : ¬IsSumOfThreeCubes m) (hp : p.Prime) (hr : r.Prime) (different : p≠r) (lp : 0<l)
    (P : On m (point X p)) (Q : On m (point X r)) (divs : ∀i : Fin 4,(l:ℤ)^3∣R m X p r i) :
    ∃T : Point ℤ,(∀i,R m X p r i=(l:ℤ)^3*T i) ∧ T 3≠0 ∧ On m T ∧
      ∀δ : ℤ,LeastDenominator m δ → δ*(l:ℤ)^3≤|R m X p r 3| := by
  have cop := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hr).mpr different)
  have nz := FinitePrimeChords.finite (P:=X p) (Q:=X r) no (by exact_mod_cast hp.ne_zero)
    (by exact_mod_cast hr.ne_zero) cop P Q
  have pos : 0<(l:ℤ)^3 := by exact_mod_cast pow_pos lp 3
  obtain ⟨T,hT,nt,eq,_⟩ := FinitePrimeChords.after_cancellation pos nz (chord_on P Q) divs
    (FinitePrimeChords.two no)
  refine ⟨T,hT,nt,eq,?_⟩
  intro δ least
  obtain ⟨_,_,_,_,lb⟩ := FinitePrimeChords.after_cancellation pos nz (chord_on P Q) divs least
  exact lb

theorem windows (n : ℤ) (adm : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (no : ¬IsSumOfThreeCubes n) (K h : ℕ) (hp : 0<h) :
    ∃B : ℕ,0<B ∧ ∀L : ℕ,∃(j q l W : ℕ) (E : ℕ → Prop) (X : ℕ → Vector),
      L≤j ∧ 0<q ∧ Squarefree q ∧ ¬Rep n q ∧
      (∀r : ℕ,r.Prime → r∣q → K<r ∧ r≤2^(j+1)) ∧
      (∀p∈window E j,q.Coprime p ∧ On ((q:ℤ)^3*n) (point X p)) ∧
      l.Prime ∧ 3<l ∧ 2^(j/2)<l*(768*h*B^2*(j+1)^2) ∧ W*(j+1)^2≤2^j ∧
      Nonempty (Match (window E j) W h (fun p r => p≠r →
        ∃T : Point ℤ,(∀i,R ((q:ℤ)^3*n) X p r i=(l:ℤ)^3*T i) ∧
          T 3≠0 ∧ On ((q:ℤ)^3*n) T ∧
          ∀δ : ℤ,LeastDenominator ((q:ℤ)^3*n) δ → δ*(l:ℤ)^3≤|R ((q:ℤ)^3*n) X p r 3|)) := by
  obtain ⟨E,B,bp,win⟩ := MatchedPrimeChords.windows n adm no K
  let H := 384*h*B^2
  have Hp : 0<H := by dsimp [H];positivity
  obtain ⟨J,aux⟩ := eventually_atTop.mp (SquareRootChordModuli.choice Hp)
  refine ⟨B,bp,?_⟩
  intro L
  obtain ⟨j,q,jl,qp,sq,absent,rough,_,wits,X,on,all⟩ := win (max J L)
  obtain ⟨l,prime,gt,lb,upper⟩ := aux j (le_trans (le_max_left ..) jl)
  let W := 384*h*l^2*(B*(j+1))^2
  have width : H*(j+1)^2*l^2=W := by dsimp [H,W];ring
  rw [width] at upper
  have room : W≤2^j := (Nat.le_mul_of_pos_right W (by positivity : 0<(j+1)^2)).trans upper
  obtain ⟨pat⟩ := all h l hp prime gt room
  refine ⟨j,q,l,W,E,X,le_trans (le_max_right ..) jl,qp,sq,absent,rough,
    fun p h => ⟨(wits p h).1,on p h⟩,prime,gt,?_,upper,
    ⟨pat.start,pat.sum,pat.pairs,pat.count,?_,pat.separate⟩⟩
  · have eq : 768*h*B^2=2*H := by dsimp [H];ring
    rwa [eq]
  · intro t ht
    obtain ⟨sub,card,sum,box,good⟩ := pat.data t ht
    refine ⟨sub,card,sum,box,?_⟩
    intro p pt r rt different
    exact at_pair absent (mem_window.mp (sub pt)).2.2.1 (mem_window.mp (sub rt)).2.2.1
      different prime.pos (on p (sub pt)) (on r (sub rt)) (good p pt r rt).2

#print axioms at_pair
#print axioms windows
end ThreeCubesResearch.MatchedChordSeparation
