import Dec30QCKitRad

/-! A collision in the ternary labels selects one projective direction. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

noncomputable def code {k : ℕ} := Fintype.equivFin (Labels k)
noncomputable def rays (k : ℕ) : Finset (Labels k) := Finset.univ.filter (fun d => code d < code (-d))
abbrev Ray (k : ℕ) := ↥(rays k)

variable {k : ℕ}

theorem is_ray {x : Labels k} : x ∈ rays k ↔ code x < code (-x) := by simp [rays]

theorem ray_nz (d : Ray k) : d.val ≠ 0 := by
  intro e
  have h := is_ray.mp d.property
  rw [e,neg_zero] at h
  exact h.false

theorem direction {a b : Labels k} (ne : a ≠ b) :
    a-b ∈ rays k ∨ b-a ∈ rays k := by
  rw [is_ray,is_ray,neg_sub,neg_sub]
  apply lt_or_gt_of_ne
  intro h
  have e := code.injective h
  apply ne
  ext i
  have l : ∀ x y : Fin 3, x-y=y-x → x=y := by decide
  exact congrArg Fin.val (l (a i) (b i) (congrFun e i))

theorem ray_card (k : ℕ) : Fintype.card (Ray k) ≤ (3^k - 1)/2 := by
  let h : Ray k × Bool → {x : Labels k // x ≠ 0} :=
    fun ⟨x,i⟩ => if i then ⟨x,ray_nz x⟩ else ⟨-x.val,neg_ne_zero.mpr (ray_nz x)⟩
  have neg (a b : Ray k) (e : -a.val=b.val) : False := by
    have l := is_ray.mp a.property
    have u := is_ray.mp b.property
    rw [←e,neg_neg] at u
    exact l.not_gt u
  have inj : Function.Injective h := by
    rintro ⟨a,i⟩ ⟨b,j⟩ eq
    cases i <;> cases j <;> simp [h] at eq ⊢
    · exact eq
    · exact (neg a b eq).elim
    · exact (neg b a eq.symm).elim
    · exact eq
  have l := Fintype.card_le_of_injective h inj
  have s := Fintype.card_subtype_lt (p:=fun x : Labels k => x ≠ 0) (x:=0) (by simp)
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_fin,
    Labels] at l s
  omega

def Tests (S : Ray k → Set ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ f : Labels k → Fin 3,
    ∀ a b, f a=f b → ∀ d : Ray k, d.val=a-b → p ∈ S d

theorem Tests.cover {S : Ray k → Set ℕ} (h : Tests S) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) (hl : s.card < k) : ∃ d : Ray k, ↑s ⊆ S d := by
  have one (p : ↥s) := h p (hs p p.property)
  choose f hf using one
  let g (a : Labels k) (p : ↥s) := f p a
  have l : Fintype.card (↥s → Fin 3) < Fintype.card (Labels k) := by
    simp only [Labels,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact pow_lt_pow_right₀ (by decide) hl
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt g l
  rcases direction ne with d|d
  · refine ⟨⟨a-b,d⟩,fun p m => ?_⟩
    exact hf ⟨p,m⟩ a b (congrFun e _) _ rfl
  · refine ⟨⟨b-a,d⟩,fun p m => ?_⟩
    exact hf ⟨p,m⟩ b a (congrFun e.symm _) _ rfl

#print axioms ray_card
#print axioms Tests.cover

end Kit

end ThreeCubesResearch.QC
