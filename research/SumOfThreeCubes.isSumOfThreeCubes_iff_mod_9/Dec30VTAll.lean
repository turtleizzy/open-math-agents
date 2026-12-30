import Dec30VTBuy

/-! Exact signed criterion using the individual tests and the fourth coordinate. -/
namespace ThreeCubesResearch.VT.Solo

open Monitor NX.Toric SumOfThreeCubes

set_option maxHeartbeats 2100000

variable {f : ℕ → ℕ} {n : ℤ}

def Reach (f : ℕ → ℕ) (n : ℤ) :=
  ∃ a b c d : ℤ, Row n a b c d ∧ Primitive a b c ∧ d≠0 ∧
    ∃ k t : ℕ, Pass f k t a b c ∧ ¬Payment k t 4 ((n.natAbs+1)*d.natAbs^3)

theorem ready (r : Universal f) {x : ℤ} (v : x≠0) {k : ℕ} (w : x.natAbs≤k) (t : ℕ) :
    Log.Quiet f (x^3) k t := fun i _ =>
  Slope.good (late r v w (show f (k+i+1) ∈ tail f k from ⟨k+i,by omega,rfl⟩)) (r.step _).1

theorem reach_iff (z : Log.Track f) : Reach f n ↔ Good n := by
  constructor
  · rintro ⟨a,b,c,d,q,r,l,k,t,w,g⟩
    obtain ⟨x,y,_,h,e,_⟩ := (any_row z q r l w).resolve_right g
    have yn : y≠0 := by intro u;exact (q.nz l).2.1 (by simp [e,u])
    refine ⟨a,b,c,d,q,r,l,(x:ℚ)/y,?_⟩
    rw [h,e]
    push_cast
    field_simp
  rintro ⟨a,b,c,d,q,r,l,w⟩
  obtain ⟨x,y,s,rfl,rfl,rfl⟩ := q.ratio l r w
  obtain ⟨xn,yn,sn⟩ := q.nz l
  let k := x.natAbs+y.natAbs+s.natAbs
  let H := (n.natAbs+1)*d.natAbs^3
  obtain ⟨t,g⟩ := pow_unbounded_of_one_lt
    ((3^(Log.overhead 1)*(k+1)^(12*1+4))^4*H^(2*1+1)) (by decide : 1<(3:ℕ))
  have u := Log.universal z
  refine ⟨_,_,_,d,q,r,l,k,t,⟨ready u (by simpa using xn) (by unfold k;omega) t,
    ready u (by simpa using yn) (by unfold k;omega) t,
    ready u (by simpa using sn) (by unfold k;omega) t⟩,fun p => ?_⟩
  exact g.not_ge ((Nat.le_self_pow (by decide : 3*1*4≠0) _).trans (p 1))

def Goal (f : ℕ → ℕ) (n : ℤ) :=
  (∃ x y : ℤ, x^3+y^3=n) ∨ ∃ g m : ℤ, 0<g ∧ n=g^3*m ∧ Reach f m

theorem signed (z : Log.Track f) (n : ℤ) : Goal f n ↔ IsSumOfThreeCubes n := by
  have e : Goal f n ↔ Menu.Goal n := by simp only [Goal,Menu.Goal,Menu.early_iff,reach_iff z]
  exact e.trans (Menu.signed n)

theorem remaining (z : Log.Track f) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) ↔
    ∀ n : ℤ, Index.Allowed n → Goal f n := by
  simpa only [signed z,Menu.signed] using Menu.remaining

#print axioms Log.construct
#print axioms ordinary
#print axioms any_row
#print axioms slope
#print axioms walk
#print axioms reach_iff
#print axioms signed
#print axioms remaining

end ThreeCubesResearch.VT.Solo
