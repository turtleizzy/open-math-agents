import Dec29StrideDet

/-! Local coplanarity of short steps and a bound on inactive stretches. -/
namespace ThreeCubesResearch.Stride

structure Path where
  T : ℕ → Vec
  step : ℕ → Vec
  q : ℕ → ℤ
  next (j : ℕ) : T (j+1) = T j+q j • step j

structure Ready (s : Path) (n : ℤ) (J : ℕ) : Prop where
  large : 1000000000000 ≤ J
  level : n≠0
  nt (i : ℕ) (hi : J ≤ i) : Bits (i/1000000000000) n
  miss (i : ℕ) (hi : J ≤ i) : cube (s.T i) - n ≠ 0
  size (i : ℕ) (hi : J ≤ i) : Width (4*i) (s.T i)
  short (i : ℕ) (hi : J ≤ i) : Width (i/1000000000000) (s.step i)
  value (i : ℕ) (hi : J ≤ i) : Deep (2*i) (cube (s.T i)-n)
  tangent (i : ℕ) (hi : J ≤ i) (k : ℕ) (hk : i ≤ k) : Deep i (polar (s.step i) (s.T k))

variable {s : Path} {J i j k : ℕ} {n : ℤ}

theorem Path.idle (s : Path) (l : i≤ k)
    (d : ∀ t, i ≤ t → t < k → s.step t = 0) : s.T k=s.T i := by
  induction k, l using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [s.next,d k hk (by omega),smul_zero,add_zero]
    exact ih (fun t ht e => d t ht (by omega))

theorem Path.in_plane (s : Path) {a b : Vec} (l : i ≤ k)
    (h : ∀ t, i ≤ t → t < k → det a b (s.step t)=0) : det a b (s.T k)=det a b (s.T i) := by
  induction k, l using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [s.next,det_update,h k hk (by omega),mul_zero,add_zero]
    exact ih (fun t ht e => h t ht (by omega))

theorem Path.fixed (s : Path) {b : Vec} (u : Vec) (l : i ≤ k)
    (h : ∀ t, i ≤ t → t < k → cross (s.step t) b=0) :
    cross (s.T k-u) b = cross (s.T i-u) b := by
  induction k, l using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [s.next,add_sub_right_comm,cross_add,cross_smul,h k hk (by omega),smul_zero,add_zero]
    exact ih (fun t ht e => h t ht (by omega))

theorem Ready.gap (w : Ready s n J) (hi : J≤ i) (l : i< k)
    (idle : ∀ t, i< t → t< k → s.step t=0) : k ≤ 8*i := by
  have hj : J ≤ i+1 := by omega
  have h := w.value k (by omega)
  rw [s.idle l (fun t ht => idle t ht)] at h
  by_contra e
  have := w.large
  exact w.miss (i+1) hj
    (((w.size _ hj).cube.sub (w.nt _ hj)).zero h (by omega))

theorem Ready.local_det (w : Ready s n J) {L : ℕ}
    (hL : J≤ L) (hi : L≤ i) (hj : L≤ j) (hk : L≤ k)
    (si : i≤100000000*L) (sj : j≤100000000*L) (sk : k≤100000000*L) :
    det (s.step i) (s.step j) (s.step k)=0 := by
  have := w.large
  let t := max i (max j k)
  have li : i≤t := le_max_left _ _
  have lj : j≤t := le_trans (le_max_left _ _) (le_max_right _ _)
  have lk : k≤t := le_trans (le_max_right _ _) (le_max_right _ _)
  exact det_criterion (n:=L/1000) (r:=L)
    ((w.short i (by omega)).mono (by omega))
    ((w.short j (by omega)).mono (by omega))
    ((w.short k (by omega)).mono (by omega))
    (w.nt L hL) w.level (by omega) ((w.value t (by omega)).down (by omega))
    ((w.tangent i (by omega) t li).down hi)
    ((w.tangent j (by omega) t lj).down hj)
    ((w.tangent k (by omega) t lk).down hk)

#print axioms Ready.gap
#print axioms Ready.local_det

end ThreeCubesResearch.Stride
