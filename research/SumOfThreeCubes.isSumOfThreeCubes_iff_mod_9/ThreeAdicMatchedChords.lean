import MatchedPrimeChords
import ModularCubePointColors
import PrimitiveChordCoordinates

/-! On a common unrepresented twist, every prescribed depth at three
occurs in equal-sum pairs of genuine prime-denominator points. Their
raw chords have content at least 3^(3b-1) at projective distance 3^(-b). -/
noncomputable section
namespace ThreeCubesResearch.ThreeAdicMatchedChords
open SumOfThreeCubes GreedyCubeTwists HarmonicFailureWindows DyadicMatchingPairs
  CubicPath CubeDescentFamily MatchedPrimeChords

theorem content {m d e : ℤ} {P Q : Vector} (a : ℕ) (dn : d≠0) (en : e≠0)
    (unit : IsCoprime (3:ℤ) (d*e)) (hp : total P=m*d^3) (hq : total Q=m*e^3)
    (close : ∀i,(3:ℤ)^(a+1)∣e*P i-d*Q i) (i : Fin 4) :
    9*((3:ℤ)^a)^3∣chord m (FinitePrimeChords.pack P d) (FinitePrimeChords.pack Q e) i := by
  choose V hV using close
  obtain ⟨A,scale,_,_,_⟩ := PrimitiveChordCoordinates.coordinates dn en (by positivity : (3:ℤ)^(a+1)≠0)
    unit.pow_left hp hq hV
  refine ⟨A i,?_⟩
  apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
  rw [scale i,pow_succ]
  ring

theorem windows (n : ℤ) (adm : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (no : ¬IsSumOfThreeCubes n) (K : ℕ) :
    ∃(E : ℕ → Prop) (B C : ℕ),0<B ∧ 0<C ∧ ∀L : ℕ,∃(j q : ℕ) (X : ℕ → Vector),
      L≤j ∧ 0<q ∧ Squarefree q ∧ ¬Rep n q ∧ q.Coprime 3 ∧
      (∀r : ℕ,r.Prime → r∣q → K<r ∧ r≤2^(j+1)) ∧
      (∀p∈window E j,q.Coprime p ∧ On ((q:ℤ)^3*n) (point X p)) ∧
      ∀a h : ℕ,0<h → 128*h*(C*(3^(a+1))^2)*(B*(j+1))^2≤2^j →
        Nonempty (Match (window E j) (128*h*(C*(3^(a+1))^2)*(B*(j+1))^2) h (fun p r =>
          (∀i : Fin 3,(3:ℤ)^(a+1)∣(r:ℤ)*X p i-(p:ℤ)*X r i) ∧
          ∀i : Fin 4,9*((3:ℤ)^a)^3 ∣ chord ((q:ℤ)^3*n) (point X p) (point X r) i)) := by
  have nn : n≠0 := by rintro rfl;exact no ⟨0,0,0,by norm_num⟩
  obtain ⟨C,cp,cap⟩ := ModularCubePointColors.three_count nn
  obtain ⟨E,B,bp,win⟩ := MatchedPrimeChords.windows n adm no (max 3 K)
  refine ⟨E,B,C,bp,cp,?_⟩
  intro L
  obtain ⟨j,q,lo,qp,sq,absent,rough,dense,wits,X,on,_⟩ := win (max L 2)
  have q3 : q.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (fun h =>
    (not_lt_of_ge (le_max_left 3 K)) (rough 3 Nat.prime_three h).1)).symm
  have p3 (p) (hp : p∈window E j) : p.Coprime 3 := by
    apply (Nat.coprime_primes (mem_window.mp hp).2.2.1 Nat.prime_three).mpr
    have lo2 : 2≤j := (le_max_right ..).trans lo
    have four : 4≤2^j := Nat.pow_le_pow_right (by decide : 0<2) lo2
    have := (mem_window.mp hp).1
    omega
  refine ⟨j,q,X,(le_max_left ..).trans lo,qp,sq,absent,q3,
    fun r pr rd => ⟨(le_max_right ..).trans_lt (rough r pr rd).1,(rough r pr rd).2⟩,
    fun p hp => ⟨(wits p hp).1,on p hp⟩,?_⟩
  intro a h hp room
  let N := 3^(a+1)
  have np : 0<N := by dsimp [N];positivity
  have mc : 0<C*N^2 := Nat.mul_pos cp (pow_pos np 2)
  have eq (p) (hp : p∈window E j) : X p 0^3+X p 1^3+X p 2^3=n*((q*p:ℕ):ℤ)^3 := by
    have e := on p hp
    change X p 0^3+X p 1^3+X p 2^3=(q:ℤ)^3*n*(p:ℤ)^3 at e
    push_cast;linear_combination e
  obtain ⟨f,color⟩ := ModularCubePointColors.color np mc n (window E j) X (cap (a+1))
    (fun p hp => (q3.mul_left (p3 p hp)).pow_right _) eq
  obtain ⟨pat⟩ := DyadicMatchingPairs.at_window E (Nat.mul_pos bp (Nat.zero_lt_succ _)) mc hp dense f room
  refine ⟨⟨pat.start,pat.sum,pat.pairs,pat.count,?_,pat.separate⟩⟩
  intro t ht
  obtain ⟨sub,sz,same,box,good⟩ := pat.data t ht
  refine ⟨sub,sz,same,box,?_⟩
  intro p pt r rt
  have close := color p (sub pt) r (sub rt) (good p pt r rt)
  have a3 : ∀i : Fin 3,(3:ℤ)^(a+1)∣(r:ℤ)*X p i-(p:ℤ)*X r i := by simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using close
  have unit : IsCoprime (3:ℤ) ((p:ℤ)*r) := (Nat.isCoprime_iff_coprime.mpr (p3 p (sub pt)).symm).mul_right
    (Nat.isCoprime_iff_coprime.mpr (p3 r (sub rt)).symm)
  exact ⟨a3,content (P:=X p) (Q:=X r) a (by exact_mod_cast (mem_window.mp (sub pt)).2.2.1.ne_zero)
    (by exact_mod_cast (mem_window.mp (sub rt)).2.2.1.ne_zero) unit (on p (sub pt)) (on r (sub rt)) a3⟩

#print axioms content
#print axioms windows
end ThreeCubesResearch.ThreeAdicMatchedChords
