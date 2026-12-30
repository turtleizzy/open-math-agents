import Dec30VTTag

/-! Avoid finite sets of cube classes at every position of a finite window on a single conic. -/
namespace ThreeCubesResearch.VT.Index

open NX.Toric Monitor PellGrid Finset WT
open scoped Classical

set_option maxHeartbeats 1800000

variable {n A C m : ℤ} {P : Test} (s : Seed n P)

theorem pattern {G : ℕ → Prop} (h : ∃ a M : ℕ, 0<M ∧ ∀ j : ℕ, G (a+M*j))
    (T : Finset (ℕ × ℚ)) :
    ∃ a M : ℕ, 0<M ∧ ∀ j : ℕ, G (a+M*j) ∧ ∀ t ∈ T,
      ¬Assigned (point s (a+M*j+t.1)).a (point s (a+M*j+t.1)).c t.2 := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨a,M,v,k⟩ := h
    exact ⟨a,M,v,fun j => ⟨k j,by simp⟩⟩
  | @insert t T _ ih =>
    obtain ⟨a,M,k,w⟩ := ih
    obtain ⟨p,b,v,g,z⟩ := exclude s k (a+t.1) t.2
    refine ⟨a+M*b,M*(p-1),Nat.mul_pos k (by omega),?_⟩
    intro j
    have l := w (b+(p-1)*j)
    rw [show a+M*b+M*(p-1)*j=a+M*(b+(p-1)*j) by ring]
    refine ⟨l.1,?_⟩
    intro y d
    rcases mem_insert.mp d with rfl|i
    · rw [show a+M*(b+(p-1)*j)+y.1=a+y.1+M*b+(p-1)*(M*j) by ring]
      exact (z.add g (dvd_mul_right _ _)).excludes
    exact l.2 _ i

theorem free_window {G : ℕ → Prop} (h : ∃ a M : ℕ, 0<M ∧ ∀ j : ℕ, G (a+M*j))
    (L : ℕ) (bad : Finset ℚ) :
    ∃ a M : ℕ, 0<M ∧ ∀ j : ℕ, G (a+M*j) ∧ ∀ i : ℕ, i<L →
      Free bad (point s (a+M*j+i)).a (point s (a+M*j+i)).c := by
  obtain ⟨a,M,k,w⟩ := pattern s h (range L ×ˢ bad)
  exact ⟨a,M,k,fun j => ⟨(w j).1,fun i y z b => (w j).2 (i,z)
    (mem_product.mpr ⟨mem_range.mpr y,b⟩)⟩⟩

def bad (H : ℕ) : Finset ℚ := (Icc (-(H:ℤ)^2) ((H:ℤ)^2)).image (fun a : ℤ => (a:ℚ))

theorem large {H : ℕ} (k : 0<H) (cn : C≠0) (z : Free (bad H) A C) :
    H<volume (A*C^2) := by
  have h1 : 1∈bad H := by
    have l : (1:ℤ)≤(H:ℤ)^2 := by
      have t : 0<(H:ℤ)^2 := by positivity
      omega
    exact mem_image.mpr ⟨1,mem_Icc.mpr (by constructor <;> omega),by simp⟩
  have h : ¬Trivial A C := by
    rintro ⟨q,e⟩
    exact z 1 h1 ⟨q,by simpa using e⟩
  obtain ⟨r,t,_,i,x,y,g,w⟩ := WT.reduce (untrivial h cn)
  by_contra! l
  have b : r.natAbs≤H^2 := by
    have d := Nat.pow_le_pow_left l 2
    change x*y=volume (A*C^2) at w
    rw [←w,mul_pow] at d
    rw [g]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)) d
  have e : (r:ℚ)∈bad H := by
    refine mem_image.mpr ⟨r,mem_Icc.mpr ?_,rfl⟩
    have b' : |r|≤(H:ℤ)^2 := by rw [←Int.natCast_natAbs];exact_mod_cast b
    exact abs_le.mp b'
  apply z r e
  refine ⟨(t:ℚ)/C,?_⟩
  have g : (A:ℚ)*C^2=r*(t:ℚ)^3 := by exact_mod_cast i
  have n : (C:ℚ)≠0 := by exact_mod_cast cn
  field_simp
  linear_combination g

theorem prime_away (H : ℕ) (k : 0<H) (l : H<volume m) :
    ∃ p : ℕ, p∈support m ∧ ¬p∣H := by
  by_contra! e
  have t : volume m ∣ H := by
    refine (Finset.prod_dvd_prod_of_subset _ _ (fun x => x) ?_).trans (Nat.prod_primeFactors_dvd H)
    intro p i
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp i).1,e _ i,k.ne'⟩
  exact (not_lt_of_ge (Nat.le_of_dvd k t)) l

#print axioms free_window
#print axioms large

end ThreeCubesResearch.VT.Index
