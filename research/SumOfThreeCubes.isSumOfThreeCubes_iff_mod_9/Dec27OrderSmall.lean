import Dec27OrderIntegral
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-!
Both directions for *all* integers, including the zero residual.
The constructions recover the specified ordered pair.
-/

namespace ThreeCubesResearch.CubicOrder
open SumOfThreeCubes

def Presents (t : Table) (x y : ℤ) : Prop :=
  t.Good ∧ t.D=x^3+y^3 ∧ t.p=3*t.L*x ∧ t.q=3*t.L*y

private theorem unit_table (x y s h : ℤ) (hs : s^2=1)
    (hh : (x+s)^2-(x+s)*(y+s)+(y+s)^2=3*h*s) :
    ∃ t : Table, Presents t x y ∧ t.L=3 := by
  let t : Table := ⟨y+s-3*h,y-h,x-h,x+s-3*h,h,h⟩
  have ha : t.A=s := by simp only [Table.A,t]; ring
  have hc : t.C=s := by simp only [Table.C,t]; ring
  have hl : t.L=3 := by
    rw [Table.L,ha,hc]
    linear_combination 3*hs
  have he : t.e= -3*y := by simp only [Table.e,t]; ring
  have hf : t.f= -x-y := by simp only [Table.f,t]; ring
  refine ⟨t,⟨⟨?_,?_⟩,?_,?_,?_⟩,hl⟩
  · simp only [Table.X,t]
    linear_combination hh
  · simp only [Table.Y,t]
    linear_combination hh
  · simp only [Table.D,t]
    linear_combination (2*h-x-y)*hh
  · rw [Table.p,ha,hc,he,hf,Table.L,ha,hc]
    ring
  · rw [Table.q,ha,hc,he,hf,Table.L,ha,hc]
    ring

theorem small_unit (x y : ℤ) (hu : ¬3 ∣ x+y) :
    ∃ t : Table, Presents t x y ∧ t.L=3 := by
  obtain ⟨s,hs,⟨m,hm⟩⟩ : ∃ s : ℤ, s^2=1 ∧ 3 ∣ x+s+(y+s) := by
    by_cases h : 3 ∣ x+y-1
    · exact ⟨1,by decide,by omega⟩
    · exact ⟨-1,by decide,by omega⟩
  refine unit_table x y s (s*(3*m^2-(x+s)*(y+s))) hs ?_
  linear_combination (x+s+(y+s)+3*m)*hm - 3*(3*m^2-(x+s)*(y+s))*hs

private theorem zero_table (x k v : ℤ) (hv : v=3*k^2-3*k*x+x^2) :
    ∃ t : Table, Presents t x (3*k-x) ∧ t.L=9 := by
  let g := v+x-k
  let h := 1+x-k
  let c := -1-v+x-2*k
  let t : Table := ⟨k-h-g,k,c,c+3-h-g,g,h⟩
  have ha : t.A=3 := by simp only [Table.A,t]; ring
  have hc : t.C=0 := by simp only [Table.C,t]; ring
  have hl : t.L=9 := by rw [Table.L,ha,hc]; decide
  have he : t.e= -3*x := by simp only [Table.e,t,c,h,g]; ring
  have hf : t.f= -3*(x-k) := by simp only [Table.f,t,c,h,g]; ring
  refine ⟨t,⟨⟨?_,?_⟩,?_,?_,?_⟩,hl⟩
  · simp only [Table.X,t,c,h,g]
    linear_combination -3*hv
  · simp only [Table.Y,t,c,h,g]
    linear_combination -3*hv
  · simp only [Table.D,t,c,h,g]
    linear_combination -3*(-5*k+v+2*x+1)*hv
  · rw [Table.p,ha,hc,he,hf,hl]
    ring
  · rw [Table.q,ha,hc,he,hf,hl]
    ring

theorem small_zero (x y : ℤ) (hz : 3 ∣ x+y) :
    ∃ t : Table, Presents t x y ∧ t.L=9 := by
  obtain ⟨k,hk⟩ := hz
  rw [show y=3*k-x by omega]
  exact zero_table x k _ rfl

def Small (r : ℤ) : Prop := ∃ t : Table, t.Good ∧ t.D=r ∧ (t.L=3 ∨ t.L=9)

theorem pair_iff (r : ℤ) : (∃ x y : ℤ, r=x^3+y^3) ↔ Small r := by
  constructor
  · rintro ⟨x,y,rfl⟩
    by_cases h : 3 ∣ x+y
    · obtain ⟨t,⟨hg,hd,_⟩,hl⟩ := small_zero x y h
      exact ⟨t,hg,hd,Or.inr hl⟩
    · obtain ⟨t,⟨hg,hd,_⟩,hl⟩ := small_unit x y h
      exact ⟨t,hg,hd,Or.inl hl⟩
  · rintro ⟨t,hg,rfl,hl⟩
    exact t.small hg hl

theorem pointwise (n : ℤ) : IsSumOfThreeCubes n ↔ ∃ z : ℤ, Small (n-z^3) := by
  constructor
  · rintro ⟨x,y,z,hn⟩
    exact ⟨z,(pair_iff _).mp ⟨x,y,sub_eq_iff_eq_add.mpr hn⟩⟩
  · rintro ⟨z,h⟩
    obtain ⟨x,y,he⟩ := (pair_iff _).mpr h
    exact ⟨x,y,z,sub_eq_iff_eq_add.mp he⟩

theorem criterion :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → ∃ z : ℤ, Small (n-z^3) := by
  refine ⟨fun h n ha => (pointwise n).mp ((h n).mpr ha),fun h n => ?_⟩
  exact ⟨mod_9_of_isSumOfThreeCubes n,fun ha => (pointwise n).mpr (h n ha)⟩

#print axioms small_unit
#print axioms small_zero
#print axioms criterion

end ThreeCubesResearch.CubicOrder
