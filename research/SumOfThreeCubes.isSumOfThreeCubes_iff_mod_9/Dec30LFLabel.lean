import Dec30LFRainbow

/-! One projective label per prime. All primes orthogonal to a fixed direction share a sharp row. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


open QC.Kit
variable {ι : Type} {κ : ℕ → ι}

variable {k : ℕ} {a' b' x' y' z' : Labels k}


def perp (u d : Ray k) := prod3 u.val d.val=0

theorem common_ray (s : Finset (Ray k)) (l : s.card < k) :
    ∃ d, ∀ u ∈ s, perp u d := by
  let g (a : Labels k) (p : ↥s) := prod3 p.val.val a
  have r : Fintype.card (↥s → Fin 3) < Fintype.card (Labels k) := by
    simp only [Labels,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact pow_lt_pow_right₀ (by decide) l
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt g r
  rcases direction ne with d|d
  · refine ⟨⟨_,d⟩,fun u m => ?_⟩
    exact (prod3_sub u.val a b).trans (sub_eq_zero.mpr (congrFun e ⟨u,m⟩))
  refine ⟨⟨_,d⟩,fun u m => ?_⟩
  exact (prod3_sub u.val b a).trans (sub_eq_zero.mpr (congrFun e.symm ⟨u,m⟩))

theorem ray_labels {S : Ray k → Set ℕ} (h : Tests S) (l : 0 < k) :
    ∃ τ : ℕ → Ray k, ∀ p : ℕ, p.Prime → ∀ d : Ray k, perp (τ p) d → p ∈ S d := by
  obtain ⟨d₀,_⟩ := common_ray (k:=k) ∅ (by simpa using l)
  let handles (p : ℕ) (w : Ray k) := p.Prime → ∀ d : Ray k, perp w d → p ∈ S d
  have a (p : ℕ) : ∃ w : Ray k, handles p w := by
    by_cases hp : p.Prime
    · obtain ⟨f,hf⟩ := h p hp
      obtain ⟨w,t⟩ := plane f l
      refine ⟨w,fun _ d eq => ?_⟩
      obtain ⟨x,y,e,u⟩ := t d.val eq
      exact hf x y e d u.symm
    exact ⟨d₀,fun e => (hp e).elim⟩
  exact Classical.skolem.mp a

def Along (τ : ℕ → Ray k) (d : Ray k) := {p : ℕ | p.Prime ∧ perp (τ p) d}

theorem ray_system (h : GoodTarget n) (l : 0 < k) :
    ∃ (τ : ℕ → Ray k) (C : ℤ) (U : Ray k → ℕ → Vec),
      0 < C ∧ ∀ d, QC.Kit.Row n (Along τ d) (U d) ∧ Sharp C (Along τ d) (U d) := by
  obtain ⟨b,_⟩ := get_base k 1
  obtain ⟨F,hf,e⟩ := b.primitive_set h
  obtain ⟨τ,u⟩ := ray_labels (b.place_tests F hf e) l
  choose K U p r g using fun d => (F d).place_row (b.no_cube d)
  let c := 1 + ∑ i, K i
  have nn (i : Ray k) (_ : i ∈ Finset.univ) := (p i).le
  have t (i : Ray k) : K i ≤ c := by
    have a := single_le_sum nn (mem_univ i)
    unfold c
    omega
  have mono (d : Ray k) : Along τ d ⊆ (F d).places :=
    fun p m => u p m.1 d m.2
  refine ⟨τ,c,U,add_pos_of_pos_of_nonneg (by decide) (sum_nonneg nn),fun d => ⟨⟨?_,?_⟩,?_⟩⟩
  · exact fun q a => (r d).1 q (a.mono (mono d))
  · exact fun q z a v => (r d).2 q z (a.mono (mono d)) v
  exact fun q a => (g d q (a.mono (mono d))).mono (t d)

#print axioms ray_labels
#print axioms ray_system

end
end ThreeCubesResearch.LF
