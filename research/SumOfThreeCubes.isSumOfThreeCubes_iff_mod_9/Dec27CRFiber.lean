import Dec27IDSmooth

/-! Taking the limit in one exponent first lets the other exponent
remain fixed throughout an infinite sequence of hits. -/

namespace ThreeCubesResearch.CR
open ThreeCubesResearch.ID Set

def cluster (A : ℕ → Set ℝ) : Set ℝ := core (fun i _ => A i)

def fiber (F : ℕ → ℕ → Set ℝ) (j : ℕ) : Set ℝ := cluster (fun i => F i j)

def envelope (F : ℕ → ℕ → Set ℝ) : Set ℝ := cluster (fiber F)

variable {p q : ℕ} {A B : ℕ → Set ℝ} {F : ℕ → ℕ → Set ℝ} {x : ℝ}

theorem cluster_witness {K : Set ℝ} (hK : IsCompact K)
    (hw : ∀ N : ℕ, ∃ i ≥ N, ∃ x ∈ A i, x ∈ K) : ∃ x ∈ cluster A, x ∈ K := by
  apply core_witness hK
  intro N
  obtain ⟨i,hi,x,hx,hk⟩ := hw N
  exact ⟨x,hk,i,N,hi,le_rfl,hx⟩

theorem cluster_near (hx : x ∈ cluster A) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ i ≥ N, ∃ y ∈ A i, |y-x| < δ := by
  obtain ⟨y,⟨i,_,hi,_,hy⟩,he⟩ :=
    Metric.mem_closure_iff.mp (mem_iInter.mp hx N) δ hd
  exact ⟨i,hi,y,hy,by rwa [Real.dist_eq,abs_sub_comm] at he⟩

theorem cluster_map {f : ℝ → ℝ} (hf : Continuous f)
    (ha : ∀ i, MapsTo f (A i) (B i)) : MapsTo f (cluster A) (cluster B) := by
  intro x hx
  apply mem_iInter.mpr
  intro N
  have hm : MapsTo f (tail (fun i _ => A i) N) (tail (fun i _ => B i) N) := by
    rintro y ⟨i,j,hi,hj,hy⟩
    exact ⟨i,j,hi,hj,ha i hy⟩
  exact hm.closure hf (mem_iInter.mp hx N)

theorem cluster_pred {f : ℝ → ℝ} (hf : Continuous f)
    (ha : ∀ i, MapsTo f (A (i+1)) (A i)) : MapsTo f (cluster A) (cluster A) := by
  intro x hx
  apply mem_iInter.mpr
  intro N
  have hm : MapsTo f (tail (fun i _ => A i) (N+1)) (tail (fun i _ => A i) N) := by
    rintro y ⟨i,j,hi,hj,hy⟩
    cases i with
    | zero => omega
    | succ i => exact ⟨i,j,by omega,by omega,ha i hy⟩
  exact hm.closure hf (mem_iInter.mp hx (N+1))

theorem envelope_nonempty (h : Tower p q F) : (envelope F).Nonempty := by
  have hw (j : ℕ) : ∃ x ∈ fiber F j, x ∈ Icc (0:ℝ) 1 := by
    apply cluster_witness isCompact_Icc
    intro N
    obtain ⟨x,hx⟩ := h.live N j
    exact ⟨N,le_rfl,Int.fract x,
      by simpa [Int.fract,sub_eq_add_neg] using h.period _ _ _ hx (-⌊x⌋),
      Int.fract_nonneg x,(Int.fract_lt_one x).le⟩
  obtain ⟨x,hx,_⟩ := cluster_witness (A:=fiber F) isCompact_Icc
    (fun N => ⟨N,le_rfl,hw N⟩)
  exact ⟨x,hx⟩

theorem envelope_circle (h : Tower p q F) : CircleSet p q (envelope F) := by
  refine ⟨isClosed_iInter (fun _ => isClosed_closure),?_,?_,?_⟩
  · intro x hx z
    have he (j : ℕ) : MapsTo (fun y : ℝ => y+z) (fiber F j) (fiber F j) := by
      apply cluster_map (by fun_prop)
      exact fun i y hy => h.period _ _ y hy z
    exact cluster_map (by fun_prop) he hx
  · intro x hx
    have he (j : ℕ) : MapsTo (fun y : ℝ => (p:ℝ)*y) (fiber F j) (fiber F j) := by
      apply cluster_pred (by fun_prop)
      exact fun i y hy => h.left _ _ y hy
    exact cluster_map (by fun_prop) he hx
  intro x hx
  have he (j : ℕ) : MapsTo (fun y : ℝ => (q:ℝ)*y) (fiber F (j+1)) (fiber F j) := by
    apply cluster_map (by fun_prop)
    exact fun i y hy => h.right _ _ y hy
  exact cluster_pred (by fun_prop) he hx

#print axioms envelope_circle
#print axioms envelope_nonempty
end ThreeCubesResearch.CR
