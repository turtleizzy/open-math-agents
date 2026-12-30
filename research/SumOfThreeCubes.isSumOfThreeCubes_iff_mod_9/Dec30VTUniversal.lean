import Dec30VTOffer
import Dec30MonitorCriterion

/-! One detecting sequence works for a chosen orbit at each admissible signed level.
The threshold is on the orbit index, independent of the height of the Pell unit. -/
namespace ThreeCubesResearch.VT.Index

open WT NX.Toric Monitor
open scoped Classical

set_option maxHeartbeats 1800000

noncomputable section

variable {n : ℤ} {P : Test} {f : ℕ → ℕ} {k t j : ℕ}

def Allowed (n : ℤ) := n≠0 ∧ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])

structure Choice (n : ℤ) where
  c : ℤ
  level : n∣c-1
  coprime : IsCoprime c (3*n)
  exact : ¬Twelve n → c=1
  seed : PellGrid.Seed n (Scaled (3*n) c)

def preferred (h : Allowed n) : Choice n := Classical.choice (by
  obtain ⟨c,x,y,z,s,_⟩ := PellGrid.level h.1 h.2
  exact ⟨⟨c,x,y,z,s⟩⟩)

abbrev numbering := Equiv.intEquivNat

def list (n : ℤ) : ℕ → ℤ :=
  if h : Allowed n then label (preferred h).seed else fun _ => 0

def schedule (i : ℕ) := list (numbering.symm i)

theorem table (h : Allowed n) : schedule (numbering n)=label (preferred h).seed := by
  rw [schedule,Equiv.symm_apply_apply,list,dif_pos h]

variable (s : PellGrid.Seed n P)

def Found (s : PellGrid.Seed n P) := ∃ j : ℕ, Trivial (point s j).a (point s j).b

theorem Found.solve (h : Found s) : ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  obtain ⟨j,h⟩ := h
  have g := (point s j).mixed
  exact g.row.solve g.dn g.pr h

theorem eventually (h : Trivial (point s j).a (point s j).b) :
    ∃ k : ℕ, ∀ f, Universal f → ∀ t : ℕ, Listens s f k t j := by
  let u := point s j
  have g := u.mixed
  obtain ⟨x,y,z,a,b,_⟩ := g.row.ratio g.dn g.pr h
  obtain ⟨v,w,_⟩ := g.row.nz g.dn
  let k := x.natAbs+y.natAbs
  refine ⟨k,?_⟩
  intro f r t i _
  have e : f (k+i+1) ∈ tail f k := ⟨k+i,by omega,rfl⟩
  change ∃ u' : ℤ, PellGrid.Cube _ (u'*u.a) ∧ PellGrid.Cube _ (u'*u.b)
  rw [a,b]
  refine ⟨1,late r ?_ (Nat.le_add_right _ _) e,late r ?_ (Nat.le_add_left _ _) e⟩
  · intro l;exact v (by simp [a,l])
  intro l;exact w (by simp [b,l])

def Early (s : PellGrid.Seed n P) (f : ℕ → ℕ) (i : ℕ) :=
  ∃ j k t : ℕ, Listens s f k t j ∧
    9*2^k*height ((i+2)*(j+1)) < 2*3^t

theorem early_iff {T : Table} {i : ℕ} (r : Detects T f) (row : T i=label s) :
    Early s f i ↔ Found s := by
  constructor
  · rintro ⟨j,k,t,h,w⟩
    exact ⟨j,detect s r row h w⟩
  rintro ⟨j,h⟩
  obtain ⟨k,w⟩ := eventually s h
  obtain ⟨t,g⟩ := pow_unbounded_of_one_lt (9*2^k*height ((i+2)*(j+1))) (by decide : 1<(3:ℕ))
  exact ⟨j,k,t,w f r.1 t,by omega⟩

theorem common (B : ℕ) :
    ∃ f, f 0=B ∧ Universal f ∧
      ∀ n : ℤ, ∀ h : Allowed n, let s := (preferred h).seed
        (∀ k : ℕ, bound s≤f k → ∀ t : ℕ, ∃ a M : ℕ, 0<M ∧
          ∀ l : ℕ, Listens s f k t (a+M*l)) ∧
        (Early s f (numbering n) ↔ Found s) ∧
        (Early s f (numbering n) → ∃ x y z : ℤ, x^3+y^3+z^3=n) := by
  obtain ⟨f,y,r⟩ := indexed schedule B
  refine ⟨f,y,r.1,?_⟩
  intro n h
  let s := (preferred h).seed
  have e := early_iff s r (table h)
  exact ⟨fun _ u _ => offer s r.1 u _,e,fun v => Found.solve s (e.mp v)⟩

theorem single (B : ℕ) :
    ∃ f, f 0=B+bound s ∧ Universal f ∧
      (∀ t : ℕ, ∃ a M : ℕ, 0<M ∧ ∀ l : ℕ, Listens s f 0 t (a+M*l)) ∧
      (Early s f 0 ↔ Found s) := by
  obtain ⟨f,y,r⟩ := indexed (fun _ => label s) (B+bound s)
  exact ⟨f,y,r.1,fun _ => offer s r.1 (by omega) _,early_iff s r rfl⟩

#print axioms common
#print axioms single

end

end ThreeCubesResearch.VT.Index
