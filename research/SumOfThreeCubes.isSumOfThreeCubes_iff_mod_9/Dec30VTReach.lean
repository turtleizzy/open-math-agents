import Dec30VTSlope
import Dec30MonitorTail

/-! No extra Pell hypothesis is needed for square-root costs on a fixed conic. -/
namespace ThreeCubesResearch.VT.Slope

open WT NX.Toric Finset Monitor

set_option maxHeartbeats 1800000

variable {n A B C D u v : ℤ} {f : ℕ → ℕ} {k t p H : ℕ} {P : Test}

def Pass (f : ℕ → ℕ) (k t : ℕ) (A B : ℤ) :=
  ∀ i : ℕ, i<t → WT.Good (f (k+i+1)) A ∧ WT.Good (f (k+i+1)) B

theorem good (h : PellGrid.Cube p (1*A)) (a : p.Prime) : WT.Good p A := by
  let : Fact p.Prime := ⟨a⟩
  rw [one_mul] at h
  obtain ⟨y,v,i⟩ := h
  exact ⟨i.trans_ne (pow_ne_zero _ v),y,i.symm⟩

theorem orbit (s : PellGrid.Seed n P) (r : Universal f) (h : bound s ≤ k) (t : ℕ) :
    ∃ A B C D : ℤ, Mixed n A B C D ∧ P A B C D ∧
      s.v^3*A*B=s.u^3*C^2 ∧ Pass f k t A B := by
  let S := (range t).image (fun i => f (k+i+1))
  have e : (↑S : Set ℕ) ⊆ tail f (bound s) := by
    intro p i
    obtain ⟨a,_,rfl⟩ := mem_image.mp i
    exact ⟨k+a,by omega,rfl⟩
  have l (p) (i : p ∈ S) : ((1:ℤ):ZMod p)≠0 := by
    let : Fact p.Prime := ⟨(r.primes (e i)).1⟩
    simp
  obtain ⟨j,a⟩ := (rich (s:=s) r e).2 (fun _ => 1) l
  obtain ⟨A,B,C,D,g,z,x,y⟩ := s.decode j
  refine ⟨A,B,C,D,g,z,?_,?_⟩
  · have d : X n s.u s.v C^2-discr s.u s.v*Y s.v A B^2=4*s.v^3*s.u^3*n^2 := by
      rw [x,y]
      exact (s.orbit j).1
    rw [NX.Toric.norm s.u s.v g.row.level,add_eq_left] at d
    exact sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left
      (mul_ne_zero (by decide) s.signs.1.ne'))
  intro i it
  have w := a _ (mem_image_of_mem (fun i => f (k+i+1)) (mem_range.mpr it))
    _ _ _ D g.row.level (by rw [x]) (by rw [y])
  exact ⟨good w.1 (r.step _).1,good w.2.1 (r.step _).1⟩

theorem reach (r : Universal f) (z : n≠0) (d : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) :
    ∃ c : ℤ, n∣c-1 ∧ IsCoprime c (3*n) ∧ (¬Twelve n → c=1) ∧
    ∃ k K : ℕ, 0<K ∧ ∀ t : ℕ, ∃ A B C D : ℤ,
      Mixed n A B C D ∧ Scaled (3*n) c A B C D ∧ Pass f k t A B ∧
      (max (volume A) (volume B))^2 ≤ K*max A.natAbs B.natAbs := by
  obtain ⟨c,y,g,j,s,_⟩ := PellGrid.level z d
  have a := s.neg.ne
  have b := s.pos.ne'
  refine ⟨c,y,g,j,bound s,_,Int.natAbs_pos.mpr (mul_ne_zero a b),?_⟩
  intro t
  obtain ⟨A,B,C,D,i,l,w,h⟩ := orbit s r le_rfl t
  exact ⟨A,B,C,D,i,l,h,square i w a b⟩

theorem forced (r : Rapid f) (h : ∀ i : ℕ, i<t → WT.Good (f (k+i+1)) A)
    (w : volume A≤H) (s : 9*2^k*height H < 3^t) : Cube A := by
  by_contra a
  have v : CubeDetect.Noncube A := by
    intro y l
    exact a ⟨y.num,by simpa only [Rat.num_pow,Rat.num_intCast] using congrArg Rat.num l.symm⟩
  exact (not_lt_of_ge ((r.large v h).trans (Nat.mul_le_mul_left _ (mono_height w)))) s

theorem solve (r : Rapid f) (g : Mixed n A B C D) (h : Pass f k t A B)
    (w : (max (volume A) (volume B))^2 ≤ H^2)
    (s : 9*2^k*height H < 3^t) : ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  have i := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp w
  obtain ⟨x,a⟩ := forced r (fun j y => (h j y).1) ((le_max_left _ _).trans i) s
  obtain ⟨y,b⟩ := forced r (fun j y => (h j y).2) ((le_max_right _ _).trans i) s
  have yn : y≠0 := by intro z;exact (g.row.nz g.dn).2.1 (by simp [b,z])
  apply g.row.solve g.dn g.pr
  refine ⟨(x:ℚ)/y,?_⟩
  rw [a,b]
  push_cast
  field_simp

#print axioms reach
#print axioms solve

end ThreeCubesResearch.VT.Slope
