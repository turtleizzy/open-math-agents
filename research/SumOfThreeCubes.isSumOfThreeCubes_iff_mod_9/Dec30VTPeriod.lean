import Dec30VTShift

/-! Uniform shift and return along every sufficiently late monitor prime. -/
namespace ThreeCubesResearch.VT

open Pell.Solution₁ Monitor

set_option maxHeartbeats 1800000

variable {n : ℤ} {q : Chart n} {p B M : ℕ} {r : ZMod p}

theorem Chart.Hit.keep [hp : Fact p.Prime] {g : q.Unit}
    (h : q.Hit p g) (hr : r^2=q.disc)
    (l : (2:ZMod p)≠0) (rn : r≠0) (E : q.Unit) (t : p-1∣M) :
    q.Hit p (g*E^M) := by
  obtain ⟨u,v⟩ := t
  let g' := g*E^M
  have z : ev r g'=ev r g := by
    unfold g'
    rw [ev_mul hr,ev_pow hr,v,pow_mul,ZMod.pow_card_sub_one_eq_one (ev_nz hr E),one_pow,mul_one]
  have c := mul_ne_zero (mul_ne_zero l rn) (ev_nz hr g)
  obtain ⟨i,j⟩ := q.split hr g'
  rw [z] at i j
  obtain ⟨a,b⟩ := q.split hr g
  have e := mul_left_cancel₀ c (i.trans a.symm)
  have f := mul_left_cancel₀ c (j.trans b.symm)
  change q.Hit p g'
  unfold Hit WT.Good at *
  rw [e,f]
  exact h

namespace Chart.Path

variable (s : q.Path)

def atIndex (j : ℕ) := s.e^(s.first+s.step*j)
def jump := s.e^s.step
def twice := s.jump^2
def lower := 4+12*q.disc.natAbs+q.a.natAbs+q.b.natAbs+n.natAbs+
  s.twice.x.natAbs+s.twice.y.natAbs

theorem add (i j : ℕ) : s.atIndex (i+j)=s.atIndex i*s.jump^j := by
  unfold atIndex jump
  rw [mul_add,←add_assoc,pow_add _ _ (s.step*j),pow_mul]

theorem positive : 0<s.twice.x ∧ 0<s.twice.y := by
  have y := grows s.e s.pos s.inc (s.step*2)
  have t := s.stride
  unfold twice jump
  rw [←pow_mul]
  exact ⟨y.1,by omega⟩

def Service (B p : ℕ) := (∀ i M : ℕ, p-1∣M → q.Hit p (s.atIndex i) →
    q.Hit p (s.atIndex (i+M))) ∧
  ∀ i : ℕ, ∃ j : ℕ, q.Hit p (s.atIndex (i+B.factorial*j))

theorem service (dp : 0<q.disc) (an : q.a≠0) (h : Strong B p) (k : s.lower≤B) :
    s.Service B p := by
  obtain ⟨hp,v,e',m,w'⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y⟩ := s.positive
  have bn : q.b≠0 := by intro z;have := q.big;simp [z] at this
  unfold lower at k
  have e := e' (12*q.disc.natAbs) (by omega) (by omega)
  have w := w' _ x.ne' (by omega)
  have l : (2:ZMod p)≠0 := by
    simpa using (PellGrid.away (x:=2) (by decide) (by omega : (2:ℤ).natAbs< p))
  obtain ⟨r,hr,rn⟩ := PellGrid.root_of_one dp (by omega) (by omega) e
  have yn : (s.twice.y:ZMod p)≠0 := PellGrid.away y.ne' (by omega)
  constructor
  · intro i M d g
    rw [s.add]
    exact g.keep hr l rn _ d
  intro i
  have z := q.level
  have t := hit_shift hr m l rn (PellGrid.away an (by omega)) (PellGrid.away bn (by omega))
    (PellGrid.away z (by omega)) (Nat.factorial_pos B) s.jump
    (fun j a b => w j a (ev_return hr s.twice (mul_ne_zero (mul_ne_zero l rn) yn) j b))
    (s.atIndex i)
  simpa only [s.add] using t

#print axioms service

end Chart.Path

end ThreeCubesResearch.VT
