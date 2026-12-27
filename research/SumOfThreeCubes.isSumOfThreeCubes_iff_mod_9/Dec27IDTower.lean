import Dec27IDProgression

/-! For an inverse orbit it is important to take the limit as both
indices tend to infinity. Accumulation on an axis does not suffice. -/

namespace ThreeCubesResearch.ID
open Set Filter Topology

structure Tower (p q : ℕ) (F : ℕ → ℕ → Set ℝ) : Prop where
  live : ∀ i j, (F i j).Nonempty
  period : ∀ i j, ∀ x ∈ F i j, ∀ z : ℤ, x+z ∈ F i j
  left : ∀ i j, ∀ x ∈ F (i+1) j, (p:ℝ)*x ∈ F i j
  right : ∀ i j, ∀ x ∈ F i (j+1), (q:ℝ)*x ∈ F i j
  apart : ∀ a : ℝ, Torsion a → ∀ C : ℝ, ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
    ∀ x ∈ F i j, C < (p:ℝ)^i*q^j*|x-a|

def tail (F : ℕ → ℕ → Set ℝ) (N : ℕ) : Set ℝ :=
  {x | ∃ i j : ℕ, N ≤ i ∧ N ≤ j ∧ x ∈ F i j}

def core (F : ℕ → ℕ → Set ℝ) : Set ℝ := ⋂ N, closure (tail F N)

variable {p q : ℕ} {F : ℕ → ℕ → Set ℝ} {a : ℝ}

theorem core_witness {A : Set ℝ} (hA : IsCompact A)
    (hw : ∀ N, ∃ x ∈ A, x ∈ tail F N) : ∃ a ∈ core F, a ∈ A := by
  choose x h1 h2 using hw
  obtain ⟨a,ha,φ,hφ,ht⟩ := hA.tendsto_subseq h1
  refine ⟨a,mem_iInter.mpr ?_,ha⟩
  intro N
  apply isClosed_closure.mem_of_tendsto ht
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop N)] with n hn
  obtain ⟨i,j,hi,hj,hx⟩ := h2 (φ n)
  exact subset_closure ⟨i,j,hn.trans hi,hn.trans hj,hx⟩

theorem Tower.core_nonempty (h : Tower p q F) : (core F).Nonempty := by
  have hw (N : ℕ) : ∃ x ∈ Icc (0:ℝ) 1, x ∈ tail F N := by
    obtain ⟨x,hx⟩ := h.live N N
    exact ⟨Int.fract x,⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩,
      N,N,le_rfl,le_rfl,by simpa [Int.fract,sub_eq_add_neg] using h.period _ _ _ hx (-⌊x⌋)⟩
  obtain ⟨a,ha,_⟩ := core_witness isCompact_Icc hw
  exact ⟨a,ha⟩

theorem Tower.circle (h : Tower p q F) : CircleSet p q (core F) := by
  refine ⟨isClosed_iInter (fun _ => isClosed_closure),?_,?_,?_⟩
  · intro x hx z
    apply mem_iInter.mpr
    intro N
    have ht : MapsTo (fun y : ℝ => y+z) (tail F N) (tail F N) := by
      rintro y ⟨i,j,hi,hj,hy⟩
      exact ⟨i,j,hi,hj,h.period i j y hy z⟩
    exact ht.closure (by fun_prop) (mem_iInter.mp hx N)
  · intro x hx
    apply mem_iInter.mpr
    intro N
    have ht : MapsTo (fun y : ℝ => (p:ℝ)*y) (tail F (N+1)) (tail F N) := by
      rintro y ⟨i,j,hi,hj,hy⟩
      cases i with
      | zero => omega
      | succ i => exact ⟨i,j,by omega,by omega,h.left i j y hy⟩
    exact ht.closure (by fun_prop) (mem_iInter.mp hx (N+1))
  intro x hx
  apply mem_iInter.mpr
  intro N
  have ht : MapsTo (fun y : ℝ => (q:ℝ)*y) (tail F (N+1)) (tail F N) := by
    rintro y ⟨i,j,hi,hj,hy⟩
    cases j with
    | zero => omega
    | succ j => exact ⟨i,j,by omega,by omega,h.right i j y hy⟩
  exact ht.closure (by fun_prop) (mem_iInter.mp hx (N+1))

theorem Tower.left_pow (h : Tower p q F) (i j k : ℕ) :
    ∀ x ∈ F (i+k) j, (p:ℝ)^k*x ∈ F i j := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro x hx
    rw [pow_succ,mul_assoc]
    exact ih _ (h.left _ _ _ hx)

theorem Tower.right_pow (h : Tower p q F) (i j k : ℕ) :
    ∀ x ∈ F i (j+k), (q:ℝ)^k*x ∈ F i j := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro x hx
    rw [pow_succ,mul_assoc]
    exact ih _ (h.right _ _ _ hx)

#print axioms Tower.circle
end ThreeCubesResearch.ID
