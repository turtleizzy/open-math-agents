import Dec26GURecReduce

/-! Arbitrarily large reciprocal pairs in prescribed signs modulo
all coefficient primes and any modulus coprime to the coefficients. -/
namespace ThreeCubesResearch.GURec.State

variable {n e : ℤ} {N : ℕ}

theorem produce_with_seed (hn : 0<n) (he : e=1 ∨ e= -1) (hnz : N≠0)
    (hc : IsCoprime (n*4) (N:ℤ)) (H : ℤ) :
    ∃ r : State ℤ, r.Strong ∧ r.a=n ∧ r.b=4 ∧
      H< |r.x| ∧ H< |r.y| ∧ H< |r.next.y| ∧
      r.x ≡ e [ZMOD (N:ℤ)] ∧ r.y ≡ e [ZMOD (N:ℤ)] ∧
      r.x ≡ e [ZMOD (n*4)] ∧ r.y ≡ e [ZMOD (n*4)] ∧
      ∃ k : ℕ, 3 ≤ k ∧ (r.go k).x=e ∧ (r.go k).y=e ∧
        ∀ j : ℕ, j ≤ k → (r.go j).Strong := by
  let p := seed n 4 e
  have pv : p.Valid := (seed_strong n 4 he).valid
  let : NeZero N := ⟨hnz⟩
  have u : IsUnit ((reduce N p).a*(reduce N p).b) := by
    dsimp [reduce,p,seed]
    simpa using (ZMod.coe_int_isUnit_iff_isCoprime _ _).mpr hc.symm
  obtain ⟨k,hk,ret⟩ := returns (reduce_valid pv N) u H.natAbs
  let q := seed (p.go (3*k)).a (p.go (3*k)).b e
  have hq : q.Strong := seed_strong _ _ he
  obtain ⟨r,hr,ea,eb,eq,lo,hi,ht,path⟩ := pull_path (p:=p) hn (le_refl 4) (3*k) hq rfl rfl
  have ret' : reduce N (p.go (3*k))=reduce N p := by rw [reduce_go,ret]
  have ra : ((p.go (3*k)).a : ZMod N)=(p.a:ZMod N) := congrArg a ret'
  have rb : ((p.go (3*k)).b : ZMod N)=(p.b:ZMod N) := congrArg b ret'
  have retq : reduce N q=reduce N p := by
    dsimp [reduce,q,seed]
    push_cast
    rw [ra,rb]
    simp [p,seed]
  have red : reduce N p=reduce N r := by
    apply go_cancel (reduce_valid pv N) (reduce_valid hr.valid N) u (3*k)
    rw [ret,←reduce_go,eq,retq]
  have dv : ((n*4).natAbs:ℤ)∣r.a*r.b := by
    rw [←ea,←eb,Int.natCast_natAbs,abs_of_pos (show 0<n*4 by positivity)]
    exact dvd_refl _
  have pair := bad_signs (n*4).natAbs hr.valid dv he k
    (by rw [eq];rfl) (by rw [eq];rfl)
  rw [Int.natCast_natAbs,abs_of_pos (show 0<n*4 by positivity)] at pair
  have h1 := hi (by omega)
  have h2 := ht (by omega)
  have h3 := abs_nonneg q.x
  exact ⟨r,hr,ea.symm,eb.symm,by omega,by omega,by omega,
    (ZMod.intCast_eq_intCast_iff ..).mp (congrArg x red.symm),
    (ZMod.intCast_eq_intCast_iff ..).mp (congrArg y red.symm),pair.1,pair.2,3*k,by omega,by rw [eq];rfl,by rw [eq];rfl,path⟩

theorem produce (hn : 0<n) (he : e=1 ∨ e= -1) (hnz : N≠0)
    (hc : IsCoprime (n*4) (N:ℤ)) (H : ℤ) :
    ∃ r : State ℤ, r.Strong ∧ r.a=n ∧ r.b=4 ∧
      H< |r.x| ∧ H< |r.y| ∧ H< |r.next.y| ∧
      r.x ≡ e [ZMOD (N:ℤ)] ∧ r.y ≡ e [ZMOD (N:ℤ)] ∧
      r.x ≡ e [ZMOD (n*4)] ∧ r.y ≡ e [ZMOD (n*4)] := by
  obtain ⟨r,h,a,b,x,y,z,t,u,v,w,_⟩ := produce_with_seed hn he hnz hc H
  exact ⟨r,h,a,b,x,y,z,t,u,v,w⟩

#print axioms produce_with_seed
#print axioms produce
end ThreeCubesResearch.GURec.State
