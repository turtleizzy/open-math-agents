import Dec30QCRayMenu

/-! Counting supports with a common identity and at most a third of a finite set per support. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

open Finset

variable {ι G : Type} [Fintype G] [DecidableEq G]

def Covered (A : ι → Finset G) (s : Finset ι) (r : ℕ) : Prop :=
  ∀ x : Fin r → G, ∃ i ∈ s, ∀ j, x j ∈ A i

omit [Fintype G] in
theorem cut_cover {A : ι → Finset G} {s : Finset ι} {r : ℕ}
    (h : Covered A s (r+1)) (x : G) :
    Covered A (s.filter (fun i => x ∈ A i)) r := by
  intro y
  obtain ⟨i,m,g⟩ := h (Fin.cons x y)
  exact ⟨i,mem_filter.mpr ⟨m,g 0⟩,fun j => by simpa using g j.succ⟩

theorem mass (A : ι → Finset G) (s : Finset ι)
    (bound : ∀ i, 3*(A i).card ≤ Fintype.card G) :
    3*(∑ x : G, (s.filter (fun i => x ∈ A i)).card) ≤ s.card * Fintype.card G := by
  have row (x : G) : (s.filter (fun i => x ∈ A i)).card =
      ∑ i ∈ s, if x ∈ A i then (1:ℕ) else 0 := by simp
  simp_rw [row]
  rw [sum_comm,Finset.mul_sum]
  calc
    _ = ∑ i ∈ s, 3*(A i).card := by simp
    _ ≤ ∑ _i ∈ s, Fintype.card G := Finset.sum_le_sum (fun i _ => bound i)
    _ = _ := by simp

theorem strict (s : Finset ι) (A : ι → Finset G) (z : G)
    (base : ∀ i, z ∈ A i) (bound : ∀ i, 3*(A i).card ≤ Fintype.card G)
    (B : ℕ) (hb : 0 < B)
    (h : ∀ x, B ≤ (s.filter (fun i => x ∈ A i)).card) : 3*B < s.card := by
  have eq : s.filter (fun i => z ∈ A i)=s := filter_true_of_mem (fun i _ => base i)
  have l : B ≤ s.card := by simpa [eq] using h z
  have bigger : B < s.card := by
    by_contra! e
    have d := mass A s bound
    have t : ∑ _ : G, B ≤ ∑ x : G, (s.filter (fun i => x ∈ A i)).card :=
      sum_le_sum (fun x _ => h x)
    rw [sum_const,card_univ,smul_eq_mul] at t
    have nz := Fintype.card_pos_iff.mpr (show Nonempty G from ⟨z⟩)
    nlinarith
  have u : ∑ _ : G, B < ∑ x : G, (s.filter (fun i => x ∈ A i)).card :=
    sum_lt_sum (fun x _ => h x) ⟨z,mem_univ _,by simpa [eq] using bigger⟩
  rw [sum_const,card_univ,smul_eq_mul] at u
  apply Nat.lt_of_mul_lt_mul_right (a:=Fintype.card G)
  apply lt_of_lt_of_le _ (mass A s bound)
  linarith

theorem count_lower (A : ι → Finset G) (z : G)
    (base : ∀ i, z ∈ A i) (bound : ∀ i, 3*(A i).card ≤ Fintype.card G)
    (s : Finset ι) (r : ℕ) (h : Covered A s r) : rayCount r ≤ s.card := by
  have g : 3^(r+1) ≤ 2*s.card+1 := by
    induction r generalizing s with
    | zero =>
      obtain ⟨i,m,_⟩ := h Fin.elim0
      have p := card_pos.mpr (show s.Nonempty from ⟨i,m⟩)
      omega
    | succ r ih =>
      let B := (3^(r+1)-1)/2
      have k : 1 ≤ 3^r := Nat.one_le_pow _ _ (by decide)
      have b : 0 < B := by unfold B;rw [pow_succ];omega
      have l := strict s A z base bound B b (fun x => by
        have t := ih _ (cut_cover h x)
        unfold B
        omega)
      unfold B at l
      rw [pow_succ]
      have odd : Odd ((3:ℕ)^(r+1)) := (show Odd (3:ℕ) by decide).pow
      obtain ⟨w,t⟩ := odd
      omega
  unfold rayCount
  omega

#print axioms count_lower

end Kit

end ThreeCubesResearch.QC
