import Dec28XSBudget

/-! Once a short coordinate is nonzero, it cannot vanish at a later depth.
Each coordinate therefore has at most one activation from zero. -/
namespace ThreeCubesResearch.XS.Binary

open Finset

def Step (x : Short) (j : ℕ) : Prop :=
  x.val (j+1)=x.val j ∨ 0≤x.val j ∧ x.val (j+1)=x.val j+2^j

def raw (a : ℤ) : Short where
  val j := a%2^j
  bound j := by
    have p := pow_pos (by decide : (0:ℤ)<2) j
    rw [abs_of_nonneg (Int.emod_nonneg _ p.ne')]
    exact Int.emod_lt_of_pos _ p
  stable j := ((Int.mod_modEq a _).trans ((Int.mod_modEq a _).symm.of_dvd
    (pow_dvd_pow _ (Nat.le_succ _)))).dvd

theorem step_of_nonneg {x : Short} {j : ℕ} (p : 0≤x.val j) (q : 0≤x.val (j+1)) :
    Step x j := by
  obtain ⟨a,ha⟩ := x.stable j
  have lo := (abs_lt.mp (x.bound j)).2
  have hi := (abs_lt.mp (x.bound (j+1))).2
  rw [pow_succ] at hi
  have h : a=0 ∨ a=1 := by
    have u := pow_pos (by decide : (0:ℤ)<2) j
    by_cases h : a<0
    · have g := mul_le_mul_of_nonneg_left (show a≤-1 by omega) u.le
      omega
    by_cases t : 2≤a
    · have g := mul_le_mul_of_nonneg_left t u.le
      omega
    omega
  rcases h with rfl|rfl
  · left; omega
  · right; exact ⟨p,by omega⟩

theorem raw_step (a : ℤ) (j : ℕ) : Step (raw a) j :=
  step_of_nonneg (Int.emod_nonneg _ (by positivity)) (Int.emod_nonneg _ (by positivity))

variable {x y z : Short} {J j N : ℕ} {n : ℤ} {A W : Finset ℕ}

theorem zero_earlier (le : J≤j) (h : x.val j=0) : x.val J=0 := by
  have u := (Exchange.congruent x le).dvd
  rw [h,sub_zero] at u
  exact Exchange.divisibility u (x.bound J)

theorem activation_at (st : Step x j) (e : ¬ Clean x j) :
    x.val j=0 ∧ x.val (j+1)≠0 := by
  rcases st with h|⟨p,h⟩
  · exact (e (Or.inl h)).elim
  have t : ¬0<x.val j := fun g => e (Or.inr ⟨g,h⟩)
  have := pow_pos (by decide : (0:ℤ)<2) j
  omega

theorem activation (st : ∀ j≥J, j∉A → Step x j) :
    ∃ B : Finset ℕ, B.card≤(if x.val J=0 then 1 else 0) ∧
      ∀ j≥J, j∉A → j∉B → Clean x j := by
  by_cases e : ∃ j≥J, j∉A ∧ ¬ Clean x j
  · obtain ⟨j,l,t,f⟩ := e
    obtain ⟨a,b⟩ := activation_at (st _ l t) f
    refine ⟨{j},by simp [zero_earlier l a],?_⟩
    intro i hi ai bi
    have ne : i≠j := by simpa using bi
    by_contra q
    obtain ⟨u,v⟩ := activation_at (st _ hi ai) q
    rcases lt_or_gt_of_ne ne with g|g
    · exact v (zero_earlier g a)
    · exact b (zero_earlier g u)
  · exact ⟨∅,by simp,fun j l a _ => by_contra (fun h => e ⟨j,l,a,h⟩)⟩

theorem triple_activation (small : |n|<2^J) (hn : ¬ Represented n) (le : J≤N)
    (h : Precise n x y z N 0)
    (st : ∀ j≥J, j∉A → Step x j ∧ Step y j ∧ Step z j) :
    ∃ B : Finset ℕ, B.card≤A.card+2 ∧ ∀ j≥J, j∉B → AllClean x y z j := by
  obtain ⟨X,hX,cX⟩ := activation (x:=x) (J:=J) (A:=A) (fun j l t => (st j l t).1)
  obtain ⟨Y,hY,cY⟩ := activation (x:=y) (J:=J) (A:=A) (fun j l t => (st j l t).2.1)
  obtain ⟨Z,hZ,cZ⟩ := activation (x:=z) (J:=J) (A:=A) (fun j l t => (st j l t).2.2)
  have nz : ¬(x.val J=0 ∧ y.val J=0 ∧ z.val J=0) := by
    rintro ⟨u,v,w⟩
    have d := terminal h le
    simp only [u,v,w,zero_pow (by decide : (3:ℕ)≠0),add_zero,zero_sub,dvd_neg] at d
    have e := Exchange.divisibility d small
    exact hn ⟨0,0,0,by rw [e]; norm_num⟩
  refine ⟨A∪X∪Y∪Z,?_,?_⟩
  · have a := card_union_le A X
    have b := card_union_le (A∪X) Y
    have c := card_union_le (A∪X∪Y) Z
    split_ifs at hX hY hZ <;> omega
  · intro j l t
    simp only [mem_union,not_or] at t
    exact ⟨cX j l t.1.1.1 t.1.1.2,cY j l t.1.1.1 t.1.2,cZ j l t.1.1.1 t.2⟩

theorem repeat_mono {g : ℕ → ℕ} (inc : ∀ J, J≤g J) (J : ℕ) {a b : ℕ} (h : a≤b) :
    repeatFrom g J a≤repeatFrom g J b := by
  induction a generalizing J b with
  | zero => exact repeat_ge inc J b
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b => exact ih (g J) (Nat.le_of_succ_le_succ h)

#print axioms triple_activation
end ThreeCubesResearch.XS.Binary
