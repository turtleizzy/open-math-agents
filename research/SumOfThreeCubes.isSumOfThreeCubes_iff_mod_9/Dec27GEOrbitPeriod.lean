import Dec27GEShiftSigns

/-! Simultaneous periodicity for coefficient units and coefficient primes. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit

variable {R G : Type*} [CommRing R] [CommGroup G]

def reverse (z : G × G) := (z.1^3/z.2,z.1)

private theorem reverse_injective : Function.Injective (reverse (G:=G)) := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  have e : x=a := congrArg Prod.snd h
  have f : x^3/y=a^3/b := congrArg Prod.fst h
  subst a
  exact Prod.ext rfl (div_right_inj.mp f)

theorem both [Finite R] [Finite G] {s : State R} (g : G × G)
    (hs : s.Valid) (u : IsUnit (s.a*s.b)) (N : ℕ) :
    ∃ k : ℕ, N<k ∧ s.go (3*k)=s ∧ reverse^[3*k] g=g := by
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (s.go (3*((N+1)*i)),reverse^[3*((N+1)*i)] g))
  have aux (i j : ℕ) (lt : i<j)
      (eq : (s.go (3*((N+1)*i)),reverse^[3*((N+1)*i)] g)=
        (s.go (3*((N+1)*j)),reverse^[3*((N+1)*j)] g)) :
      ∃ k : ℕ, N<k ∧ s.go (3*k)=s ∧ reverse^[3*k] g=g := by
    refine ⟨(N+1)*(j-i),lt_of_lt_of_le (Nat.lt_succ_self N)
      (Nat.le_mul_of_pos_right _ (by omega)),?_⟩
    have he : 3*((N+1)*j)=3*((N+1)*(j-i))+3*((N+1)*i) := by
      rw [←mul_add,←mul_add,Nat.sub_add_cancel lt.le]
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    rw [he,go_add] at a
    rw [he,Nat.add_comm (3*((N+1)*(j-i))) _,Function.iterate_add_apply] at b
    exact ⟨(go_cancel hs (hs.travel _) u _ a).symm,
      (reverse_injective.iterate _ b).symm⟩
  rcases ne.lt_or_gt with h|h
  · exact aux i j h eq
  exact aux j i h eq.symm

theorem zero_reverse {s : State R} (h : s.Valid) (hz : s.a*s.b=0) (k : ℕ) (g : Rˣ × Rˣ)
    (x : (s.go k).x=g.1) (y : (s.go k).y=g.2) :
    s.x=(reverse^[k] g).1 ∧ s.y=(reverse^[k] g).2 := by
  induction k generalizing s with
  | zero => exact ⟨x,y⟩
  | succ k ih =>
    rw [go_shift] at x y
    obtain ⟨a,b⟩ := ih h.step (zero_step hz) x y
    rw [Function.iterate_succ_apply']
    let z := reverse^[k] g
    change s.y=↑z.1 at a
    change s.next.y=↑z.2 at b
    refine ⟨?_,a⟩
    apply z.2.isUnit.mul_right_cancel
    change s.x*↑z.2=↑((z.1^3/z.2)*z.2)
    rw [div_mul_cancel,Units.val_pow_eq_pow_val,←b,←a,h.exchange,hz,add_zero]

#print axioms both
#print axioms zero_reverse
end ThreeCubesResearch.GURec.State.Shift.Orbit
