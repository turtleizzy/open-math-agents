import Dec30VTBlock
import Dec30VTFull

/-! The logarithmic-derivative tests applied separately to the two linear factors. -/
namespace ThreeCubesResearch.VT

open WT Solo

set_option maxHeartbeats 1700000

variable {m n U V : ℤ} {p : Chart n} {f : ℕ → ℕ} {k t H : ℕ}

theorem volume_pair (ne : m≠0) (x : Pair m H) : volume m ≤ H := by
  obtain ⟨a,b,h,rfl⟩ := x
  obtain ⟨i,j⟩ := pair_pos ne h
  have g := Nat.mul_pos i j
  apply Nat.le_of_dvd g
  refine (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) ?_).trans
    (Nat.prod_primeFactors_dvd (a*b))
  intro p w
  obtain ⟨r,e,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp w).1
  rw [h] at e
  refine Nat.mem_primeFactors.mpr ⟨r,?_,g.ne'⟩
  rcases r.dvd_mul.mp e with l|l
  · exact dvd_mul_of_dvd_left l _
  exact dvd_mul_of_dvd_right (r.dvd_of_dvd_pow l) _

private theorem cube_or_cost (z : Log.Track f) (v : Log.Quiet f m k t)
    (q : Pair m H) (x : H≤p.price U V) (ha : p.a≠0) :
    Cube m ∨ Payment k t 4 (p.factor*p.size U V) := by
  by_cases i : Cube m
  · exact .inl i
  have h : CubeDetect.Noncube m := by
    intro y l
    exact i ⟨y.num,by simpa only [Rat.num_pow,Rat.num_intCast] using congrArg Rat.num l.symm⟩
  exact .inr (spend z h v
    ((Nat.pow_le_pow_left ((volume_pair h.ne q).trans x) _).trans (p.price_fourth ha U V)))

namespace Chart

theorem gate (z : Log.Track f) (ha : p.a≠0) (h : p.Ready U V)
    (x : Log.Quiet f (p.P U V) k t) (y : Log.Quiet f (p.b^2*V) k t) :
    Cube (p.C U V) ∨ Payment k t 4 (p.factor*p.size U V) := by
  have i : Pair (p.P U V) (p.P U V).natAbs := ⟨(p.P U V).natAbs,1,by simp⟩
  have j : Pair (p.b^2*V) (p.b.natAbs*V.natAbs) :=
    ⟨V.natAbs,p.b.natAbs,by rw [Int.natAbs_mul,Int.natAbs_pow,mul_comm],mul_comm _ _⟩
  rw [h.third]
  exact or_iff_not_imp_right.mpr (fun w =>
    ⟨(cube_or_cost z x i (le_max_left _ _) ha).resolve_right w,
     (cube_or_cost z y j (le_max_right _ _) ha).resolve_right w⟩)

theorem Path.early (s : p.Path) (z : Log.Track f) (ha : p.a≠0) {a : ℕ}
    (h : s.Block f k t a)
    (v : ¬Payment k t 4 (p.factor*p.size (p.U (s.atIndex a)) (s.atIndex a).y)) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  let e := s.atIndex a
  have i := (s.apply a).1
  have q : p.Q (p.U e) e.y=1 := (p.norm _ _).trans e.prop
  exact i.solve q ((gate z ha i (fun j u => (h j u).1)
    (fun j u => (h j u).2)).resolve_right v)

#print axioms gate
#print axioms Path.early

end Chart

end ThreeCubesResearch.VT
