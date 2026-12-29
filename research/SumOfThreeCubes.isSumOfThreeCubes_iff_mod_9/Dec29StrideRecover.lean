import Dec29StrideSquare

/-! A coherent sequence with growing digits and surplus in each completion forces integer cubes. -/
namespace ThreeCubesResearch.Stride

open XS

def Populated (U : Vec) (v : ℕ → Vec) (n : ℤ) (L : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ X Y Z : ℤ_[p], Carrier U v n L (X:ℚ_[p]) Y Z

variable {s : Path} {n : ℤ} {U : Vec} {v : ℕ → Vec} {L : ℕ}

theorem Populated.rotate (r : Populated U v n L) :
    Populated (rot U) (fun i => rot (v i)) n L := by
  intro p _
  obtain ⟨X,Y,Z,h⟩ := r p
  exact ⟨Y,Z,X,h.rotate⟩

theorem coordinate {X Y Z : ℤ_[2]} (hn : ¬Represented n)
    (r : Populated U v n L) (h : Carrier U v n L (X:ℚ_[2]) Y Z) : ZInt X := by
  obtain ⟨a,ha⟩ := unique_square hn U v L
  obtain ⟨b,hb⟩ := unique_square hn (rot U) (fun i => rot (v i)) L
  obtain ⟨c,hc⟩ := unique_square hn (rot (rot U)) (fun i => rot (rot (v i))) L
  have nz : n≠0 := fun e => hn ⟨0,0,0,by simp [e]⟩
  have x : RatValue ((X:ℚ_[2])^2) := ⟨a,ha h⟩
  have y : RatValue ((Y:ℚ_[2])^2) := ⟨b,hb h.rotate⟩
  have z : RatValue ((Z:ℚ_[2])^2) := ⟨c,hc h.rotate.rotate⟩
  have fx : RatValue (X:ℚ_[2]) := by
    refine root_radical nz x y z ?_ ?_ h.value
    · intro e
      exact hn (single (x:=(Z:ℚ_[2])) ⟨Z,rfl⟩ z (by linear_combination h.value-e))
    · intro e
      exact hn (single (x:=(Y:ℚ_[2])) ⟨Y,rfl⟩ y (by linear_combination h.value-e))
  apply Radix.recover_square fx a (ha h)
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,w,t,e⟩ := r p
  exact Radix.good_den (p:=p) ⟨u^2,by rw [PadicInt.coe_pow,ha e]⟩

theorem Precise.recover (a : Precise s n) : Represented n := by
  by_contra hn
  obtain ⟨J,w⟩ := ready a hn
  obtain ⟨L,hL⟩ := w.persist
  have r : Populated (s.T L) s.step n L := by
    intro p hp
    obtain ⟨e,M,q⟩ := a.other p hp.out
    exact ⟨q.limit 0,q.limit 1,q.limit 2,q.support hL⟩
  obtain ⟨X,Y,Z,h⟩ := r 2
  obtain ⟨x,hx⟩ := coordinate hn r h
  obtain ⟨y,hy⟩ := coordinate hn r.rotate h.rotate
  obtain ⟨z,hz⟩ := coordinate hn r.rotate.rotate h.rotate.rotate
  have eq := h.value
  rw [←hx,←hy,←hz] at eq
  exact hn ⟨x,y,z,by exact_mod_cast eq⟩

#print axioms coordinate
#print axioms Precise.recover

end ThreeCubesResearch.Stride
