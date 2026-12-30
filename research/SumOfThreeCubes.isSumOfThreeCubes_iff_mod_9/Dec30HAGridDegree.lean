import Dec30HAGridSum

/-! Mod-two degree of a cubical labeling carrying each pair of faces to the corresponding pair. -/
namespace ThreeCubesResearch.HA.Grid

open Finset
open scoped Classical
set_option maxHeartbeats 1100000
noncomputable section

variable {m n i j k a b N : ℕ}

variable {S : Finset ℕ} {f : Data} {x y : Point} {v : Value}

structure Faces (N : ℕ) (f : Data) : Prop where
  left : ∀ i x, x i = 0 → f i x = 0
  right : ∀ i x, x i = N → f i x = 1

theorem Faces.hold (r : Faces N f) (u : i ∉ S) (c : x i = 0 ∨ x i = N)
    (l : i < n) : flux f n S x = 0 := by
  rcases c with e|e
  · exact flat l (fun y v => r.left i y ((v.off u).trans e))
  exact flat l (fun y v => r.right i y ((v.off u).trans e))

theorem Faces.degree (r : Faces N f) (z : ∀ i < n, x i = 0) :
    total N n (flux f n (range n)) x = 1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    let g (i) (u : Point) := f n u * flux f n ((range (n+1)).erase i) u
    have e : flux f (n+1) (range (n+1)) = fun u => ∑ i ∈ range (n+1), diff i (g i) u := by
      rw [flux];rfl
    have p : x n = 0 := z _ (by omega)
    rw [e,total_sum N (n+1) (fun i => diff i (g i))]
    rw [sum_eq_single_of_mem n (mem_range.mpr (by omega))]
    · rw [telescope]
      have l : total N n (g n) x = 0 := by
        rw [total_same (k:=fun _ => 0) N (le_refl n),total_zero]
        intro y v
        simp [g,r.left n y (v.trans p)]
      have h : (range (n+1)).erase n = range n := by
        ext i; simp only [mem_range,mem_erase]; omega
      have j : total N n (g n) (step x n N) = total N n (flux f n (range n)) (step x n N) := by
        apply total_same N (le_refl n)
        intro y v
        have u : y n = N := by simpa [step,p] using v
        simp [g,h,r.right n y u]
      rw [l,j,sub_zero]
      apply ih
      intro i hi
      simp [step,z i (by omega),show i ≠ n by omega]
    intro i a b
    have k := mem_range.mp a
    apply interior (z _ k) k
    intro y d
    have w := r.hold (S:=(range (n+1)).erase i) (by simp : i ∉ (range (n+1)).erase i) d (show i < n by omega)
    simp only [g,w,mul_zero]

def Cell (N n : ℕ) (x : Point) := ∀ i < n, x i < N

theorem cell_exists {h : Signal} (a : total N n h x ≠ 0) (z : ∀ i < n, x i = 0) :
    ∃ y, Cell N n y ∧ (∀ i ≥ n, y i = x i) ∧ h y ≠ 0 := by
  induction n generalizing x with
  | zero => exact ⟨x,by simp [Cell],fun _ _ => rfl,a⟩
  | succ n ih =>
    rw [total] at a
    obtain ⟨j,u,v⟩ := exists_ne_zero_of_sum_ne_zero a
    obtain ⟨y,b,c,d⟩ := ih v (fun i g => by simp [step,z i (by omega),show i ≠ n by omega])
    refine ⟨y,?_,?_,d⟩
    · intro i l
      by_cases e : i=n
      · subst i
        rw [c n le_rfl]
        simpa [step,z n (by omega)] using mem_range.mp u
      exact b i (by omega)
    intro i l
    rw [c i (by omega)]
    simp [step,show i ≠ n by omega]

theorem Faces.unflat (h : Faces N f) (n : ℕ) :
    ∃ x, Cell N n x ∧ ∀ i < n, ∀ c : Value, ¬ ∀ y, Corner (range n) x y → f i y = c := by
  have d := h.degree (n:=n) (x:=fun _ => 0) (fun _ _ => rfl)
  obtain ⟨x,u,_,y⟩ := cell_exists (by rw [d];exact one_ne_zero : total N n
    (flux f n (range n)) (fun _ => 0) ≠ 0) (fun _ _ => rfl)
  exact ⟨x,u,fun _ j _ k => y (flat j k)⟩

#print axioms Faces.degree
#print axioms Faces.unflat

end
end ThreeCubesResearch.HA.Grid
