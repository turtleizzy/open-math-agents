import Dec30NXProgression

/-! A polynomial progression of rows at any allowed fixed precision. -/

namespace ThreeCubesResearch.NX
open MarkedShift Dec27GE GUCone.Approx

set_option maxHeartbeats 2000000

namespace SplitShift
open Filter

structure Run (n M σ : ℤ) where
  g : ℤ
  C₀ : ℤ
  D : ℤ
  α : ℤ
  p : ℤ
  B : ℕ → ℤ
  u : ℕ → ℤ
  t : ℕ → ℤ
  a : ℕ → ℤ
  v : ℕ → ℤ
  A : ℕ → ℤ
  j : ℕ → ℤ
  hg : 0<g
  hc : 0<C₀
  hd : 0<σ*n*D
  ha : n*α<0
  step : ∀ i : ℕ, Stage n M g C₀ D (α*i+p) (B i) (u i) (t i) (a i) (v i) (A i) (j i)

variable {n M g b l d σ : ℤ}

theorem run_of_seed (s : Seed n (12*M) g b l d) (hg : 0<g)
    (hm : 0<M) (hn : n≠0) (hs : σ^2=1) : Nonempty (Run n M σ) := by
  let p := b^2+3*g*d
  let C₀ := base n g p
  let K := scale g M
  have hc : 0<C₀ := by unfold C₀ base; positivity
  have hk : 0<K := by unfold K scale; positivity
  obtain ⟨b',hb,hd⟩ := choose_bias hg hc hk hn hs p b
  let D := bias n g C₀ p b'
  let α := -(n*(C₀*(g^12*K)))
  have ha : n*α<0 := by
    rw [show n*α= -(n^2*C₀*g^12*K) by unfold α;ring]
    exact neg_neg_of_pos (by positivity)
  have f (i : ℕ) : ∃ B u t a v A j, Stage n M g C₀ D (α*i+p) B u t a v A j :=
    stage s rfl rfl rfl hb rfl (Int.modEq_iff_dvd.mpr ⟨n*i,by unfold α;ring⟩)
  choose B u t a v A j step using f
  exact ⟨g,C₀,D,α,p,B,u,t,a,v,A,j,hg,hc,hd,ha,step⟩

theorem run (hn : n≠0) (hm : 0<M) (hc : Allowed n M) (hs : σ^2=1) :
    Nonempty (Run n M σ) := by
  obtain ⟨i,g,b,l,d,gl,_,_,lv,twr,_⟩ :=
    (towers hm hc true (L:=1) (U:=2) (by norm_num) (by norm_num)).exists
  have hg : 0<g := by
    have x : (0:ℝ)<g := lt_of_le_of_lt (by positivity) gl
    exact_mod_cast x
  obtain ⟨b',l',d',v⟩ := seeds_at lv twr 1
  rw [pow_one] at v
  exact run_of_seed v hg hm hn hs

#print axioms run_of_seed
#print axioms run

end SplitShift

end ThreeCubesResearch.NX
