import Dec27CRExpand
import Dec27CRReduce

/-! A polynomial equation for the leading coefficients on each lower face. -/

namespace ThreeCubesResearch.CubicReturn
open Polynomial

def offset (b : ℕ → ℕ) (e i : ℕ) : ℤ := 3*(b i:ℤ)-e

variable {K R : Type*} [CommRing R] [IsDomain R] [Field K]
  {s : Finset ℕ} {e j l : ℕ} {p q : ℤ} {b : ℕ → ℕ} {a : Block}
  {π r : R} {ρ : R →+* K} {v : ℕ → V R}

def cost (b : ℕ → ℕ) (e l : ℕ) (p q : ℤ) (a : Block) :=
  (3*q) * ((sumval b a : ℤ)-e) + p * ((l:ℤ)-9)

theorem cost_eq (sa : a ∈ slice s l) :
    cost b e l p q a = height 3 (offset b e) p q a.1 +
      height 3 (offset b e) p q a.2.1 + height 3 (offset b e) p q a.2.2 := by
  rw [←(slice_mem.mp sa).2]
  unfold cost height offset sumval degreeOf
  push_cast
  ring

theorem cost_min (lo : Lowest 3 s (offset b e) p q j) (sa : a ∈ slice s l) :
    3*height 3 (offset b e) p q j ≤ cost b e l p q a ∧
    (cost b e l p q a = 3*height 3 (offset b e) p q j ↔
      a ∈ slice (bottom s (offset b e) p q j) l) := by
  obtain ⟨⟨m₁,m₂,m₃⟩,he⟩ := slice_mem.mp sa
  have e₁ := lo a.1 m₁
  have e₂ := lo a.2.1 m₂
  have e₃ := lo a.2.2 m₃
  have eq := cost_eq (b:=b) (e:=e) (p:=p) (q:=q) sa
  simp only [slice_mem,bottom,Finset.mem_filter,m₁,m₂,m₃,he, and_true,true_and]
  omega

def residue (ρ : R →+* K) (v : ℕ → V R) (i : ℕ) (k : Fin 3) := ρ (v i k)

theorem layer (np : π ≠ 0) (rp : ρ π=0) (nr : ρ r ≠ 0)
    (h : form (table s (scaled π b v)) = C (π^e*r)*X^9)
    (hq : 0 < q) (lo : Lowest 3 s (offset b e) p q j) :
    height 3 (offset b e) p q j ≤ 0 ∧
    form (chart (bottom s (offset b e) p q j) (residue ρ v)) =
      if height 3 (offset b e) p q j=0 then C (ρ r)*X^9 else 0 := by
  have hj : height 3 (offset b e) p q j ≤ 0 := by
    have h₉ := exact_coeff h 9
    rw [if_pos rfl] at h₉
    obtain ⟨a,sa,he⟩ := leading_bound np rp h₉ nr
    apply nonpos_of_mul_nonpos_right _ (by decide : (0:ℤ)<3)
    refine (cost_min lo sa).1.trans ?_
    unfold cost
    norm_num
    exact mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ 3*q) (by omega)
  refine ⟨hj,?_⟩
  ext l
  let B := bottom s (offset b e) p q j
  change (form (table B (residue ρ v))).coeff l = _
  rw [convolution]
  have wh := weighted np rp (by omega : 0 < 3*q) (show 3*height 3 (offset b e) p q j ≤ 0 by omega) l (exact_coeff h l) (fun i si => (cost_min lo si).1)
  have sw : (slice s l).filter
      (fun a => cost b e l p q a = 3*height 3 (offset b e) p q j) = slice B l := by
    ext a
    rw [Finset.mem_filter]
    have sub (ha : a ∈ slice B l) : a ∈ slice s l := by
      obtain ⟨⟨h₁,h₂,h₃⟩,hl⟩ := slice_mem.mp ha
      exact slice_mem.mpr ⟨⟨(Finset.mem_filter.mp h₁).1,(Finset.mem_filter.mp h₂).1,
        (Finset.mem_filter.mp h₃).1⟩,hl⟩
    exact ⟨fun x => (cost_min lo x.1).2.mp x.2,fun x =>
      ⟨sub x,(cost_min lo (sub x)).2.mpr x⟩⟩
  rw [←sw,Finset.sum_filter]
  have et (i : Block) : tri (residue ρ v) i = ρ (tri v i) := by
    simp only [tri,residue,map_add,map_mul]
  simp_rw [et]
  refine wh.trans ?_
  by_cases ez : height 3 (offset b e) p q j=0 <;> simp [ez]

#print axioms layer
end ThreeCubesResearch.CubicReturn
