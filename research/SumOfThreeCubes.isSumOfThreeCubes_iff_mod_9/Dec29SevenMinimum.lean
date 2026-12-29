import Dec29SevenGrid

/-! The shortest vector of the kernel is controlled by the minimum cross product. -/
namespace ThreeCubesResearch.Seven

open Stride FX.Mesh Finset

variable {q : ℕ} {J u : Vec} {Q a L R : ℤ}

theorem minimum (p : 0< q) (J : Vec) :
    ∃ u, ker q J u ∧ u≠0 ∧ ∀ v, ker q J v → v≠0 → sz u ≤ sz v := by
  classical
  have h : ∃ k : ℕ, ∃ v, ker q J v ∧ v≠0 ∧ (sz v).natAbs=k := by
    refine ⟨_,![(q:ℤ),0,0],?_,?_,rfl⟩
    · simp [ker,dot]
    · intro e
      have f := congrFun e 0
      simp at f
      omega
  obtain ⟨w,a,b,c⟩ := Nat.find_spec h
  refine ⟨w,a,b,?_⟩
  intro v hv ne
  have m := Nat.find_min' h (show ∃ u, ker q J u ∧ u≠0 ∧ (sz u).natAbs=(sz v).natAbs
    from ⟨v,hv,ne,rfl⟩)
  have := sz_nonneg w
  have := sz_nonneg v
  omega

theorem pick_radius (sq : L^3≤ Q^2) (p : 0< Q) (l : 0< L) (pa : 0< a)
    (e : 1024*a*Q< L^2) :
    ∃ R : ℤ, 0< R ∧ a≤2*R ∧ 4*a*R< L ∧ 4*Q< a*R^2 := by
  have b : L≤ Q := by
    by_contra! bad
    have h := pow_lt_pow_left₀ bad p.le (by decide : (3:ℕ)≠0)
    linarith [show Q^2≤ Q^3 by exact pow_le_pow_right₀ (by omega) (by decide)]
  have c : 1024*a< L := by
    apply lt_of_mul_lt_mul_right _ l.le
    linarith [mul_le_mul_of_nonneg_left b pa.le]
  have y : 1024*a^2< L := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg Q)
    have e2 := pow_lt_pow_left₀ e (by positivity) (by decide : (2:ℕ)≠0)
    linarith [mul_le_mul_of_nonneg_left sq l.le, show 0≤ a^2*Q^2 by positivity]
  let S := L/(8*a)
  have f : S*(8*a)≤ L := Int.ediv_mul_le _ (by positivity)
  have g : L<(S+1)*(8*a) := Int.lt_ediv_add_one_mul_self _ (by positivity)
  have k : L<16*a*S := by linarith
  have z : a≤2*S := by apply le_of_mul_le_mul_left _ pa;linarith
  refine ⟨S,by omega,z,by linarith,?_⟩
  apply lt_of_mul_lt_mul_left _ pa.le
  linarith [pow_lt_pow_left₀ k l.le (by decide : (2:ℕ)≠0)]

def areas (q : ℕ) (J : Vec) (L : ℤ) :=
  ∀ u v, ker q J u → ker q J v → cross u v≠0 → L≤ sz (cross u v)

theorem kernel_min (p : 0< q) (l : 0< L) (sq : L^3≤(q:ℤ)^2)
    (two : areas q J L) (u : Vec) (hu : ker q J u) (nu : u≠0) :
    L^2 ≤ 1024*sz u*(q:ℤ) := by
  obtain ⟨v,hv,nv,low⟩ := minimum p J
  apply le_trans _ (show 1024*sz v*(q:ℤ)≤1024*sz u*(q:ℤ) by gcongr; exact low _ hu nu)
  by_contra! e
  obtain ⟨S,ps,w,k,g⟩ := pick_radius sq (by positivity) l (sz_pos nv) e
  obtain ⟨A,h,b,d⟩ := dense p J S ps.le
  have f : (A.card:ℤ)*sz v ≤ 4*S := by
    apply rank_one b nv w (fun x hx y hy ne => low _ (d x hx y hy) (sub_ne_zero.mpr ne))
    intro x hx y hy
    by_contra ne
    have u := (two _ _ hv (d x hx y hy) ne).trans (cross_sz v (x-y))
    have t : sz (x-y)≤2*S := (sub_sz _ _).trans (by linarith [b x hx,b y hy])
    linarith [mul_le_mul_of_nonneg_left t (sz_nonneg v)]
  have r : S^3 ≤ (q:ℤ)*A.card := (pow_le_pow_left₀ ps.le (by omega : S≤ S+1) 3).trans h
  linarith [mul_le_mul_of_nonneg_left r (sz_nonneg v),mul_le_mul_of_nonneg_left f
    (by positivity : (0:ℤ)≤ q),mul_lt_mul_of_pos_left g ps]

#print axioms kernel_min

end ThreeCubesResearch.Seven
