import Dec29BlockRational

/-! Exact membership in a fixed tangent plane and exponential dyadic approximation. -/
namespace ThreeCubesResearch.Block

open Stride XS

def residual (s : Path) (A : Vec) (D : ℤ) (j : ℕ) := A-D • s.T j

structure Center (s : Path) (n D : ℤ) (A : Vec) (I : ℕ) : Prop where
  nz : D≠0
  level : cube A=n*D^3
  plane : ∀ j ≥ I, polar (residual s A D j) A = 0
  close : ∀ r j, I+r≤ j → ∀ i, Deep r (residual s A D j i)

variable {s : Path} {n D : ℤ} {I J L : ℕ} {A : Vec}

theorem along_plane {X Y Z : ℚ_[2]}
    (u : Carrier (s.T L) s.step n L X Y Z)
    (x : (A 0:ℚ_[2])=D*X) (y : (A 1:ℚ_[2])=D*Y) (z : (A 2:ℚ_[2])=D*Z) :
    cube A=n*D^3 ∧ ∀ j ≥ L, polar (residual s A D j) A=0 := by
  have e : cube A=n*D^3 := by
    suffices ((cube A:ℤ):ℚ_[2])=((n*D^3:ℤ):ℚ_[2]) by exact_mod_cast this
    unfold cube
    push_cast
    rw [x,y,z]
    linear_combination (D:ℚ_[2])^3*u.value
  refine ⟨e,?_⟩
  intro j lj
  have t : (s.T j 0:ℚ_[2])*X^2+s.T j 1*Y^2+s.T j 2*Z^2=n := by
    induction j, lj using Nat.le_induction with
    | base => exact u.plane
    | succ j l ih =>
      rw [s.next]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul]
      linear_combination ih+(s.q j:ℚ_[2])*u.tangent j l
  suffices ((polar (residual s A D j) A:ℤ):ℚ_[2])=0 by exact_mod_cast this
  simp only [residual,polar,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_sub,
    Int.cast_mul,Int.cast_pow,x,y,z]
  linear_combination (D:ℚ_[2])^3 * (u.value-t)

theorem center (q : Rate s n 2 1 J) (ps : Persistent s n L) (hn : ¬Represented n) :
    ∃ D A, Center s n D A (J+L) := by
  have h := q.support ps
  obtain ⟨D,A,d,x,y,z⟩ := common (X:=q.limit 0) (Y:=q.limit 1) (Z:=q.limit 2) hn h
  obtain ⟨e,g⟩ := along_plane h x y z
  refine ⟨D,A,d,e,fun j l => g j (by omega),?_⟩
  intro r j l i
  have u : (A i:ℤ_[2])=D*q.limit i := by
    apply PadicInt.ext
    push_cast
    fin_cases i
    · exact x
    · exact y
    · exact z
  have v := congrArg (PadicInt.toZModPow r) u
  rw [map_intCast,map_mul,map_intCast,q.read _ (by omega : J+r*1≤ j)] at v
  have w : (↑(2^r:ℕ):ℤ) ∣ A i-D*s.T j i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by push_cast; exact sub_eq_zero.mpr v)
  simpa [residual,Deep] using w

#print axioms center

end ThreeCubesResearch.Block
