import Dec30QCPatchPrism

/-! Two different points in the prism give a nonzero vector in the gradient lattice. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ r g h : ℕ}

open Finset

def point (A : Vec) (l : Quad) : Vec :=
  ![l.1.1,(l.1.1*(A 1)^2)/(A 0)^2+l.2.1,(l.1.1*(A 2)^2)/(A 0)^2+l.2.2]

def value (A U : Vec) (Q : ℕ) (l : Quad) (i : Fin 3) :=
  (point A l i-l.1.2*(U i)^2)%(↑(Q^2:ℕ):ℤ)

def code (A U : Vec) (Q : ℕ) (l : Quad) : ℤ × ℤ × ℤ :=
  (value A U Q l 0,value A U Q l 1,value A U Q l 2)

variable {l m : Quad}

theorem same (e : code A U Q l=code A U Q m) :
    ∀ i, (↑(Q^2:ℕ):ℤ) ∣ (point A l-point A m) i-((l.1.2:ℤ)-m.1.2)*U i^2 := by
  have h (i : Fin 3) : value A U Q l i=value A U Q m i := by
    unfold code at e
    rcases Prod.mk.inj e with ⟨x,y⟩
    obtain ⟨z,w⟩ := Prod.mk.inj y
    fin_cases i
    · exact x
    · exact z
    · exact w
  intro i
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp
    (show point A m i-m.1.2*U i^2 ≡ point A l i-l.1.2*U i^2 [ZMOD (↑(Q^2:ℕ):ℤ)]
      from (h i).symm)
  exact ⟨k,by rw [Pi.sub_apply];linear_combination hk⟩

theorem sep (h : Pole n D A U p (Q^2)) (pc : n.natAbs=C) (pl : 0 < C)
    (a : l ∈ prism C L Q) (b : m ∈ prism C L Q)
    (ne : l ≠ m) (e : code A U Q l=code A U Q m) :
    point A l - point A m ≠ 0 := by
  intro v
  have d := h.at_grad (same e)
  rw [v,show dot U 0=0 by simp [dot],zero_sub,dvd_neg] at d
  have y : ((l.1.2:ℤ)-m.1.2)*n=0 := by
    apply MeshSharp.zero_of_small_dvd d
    have la : l.1.2*(2*C) ≤ Q^2 :=
      ramp_le (by positivity) (mem_product.mp (mem_product.mp a).1).2
    have lb : m.1.2*(2*C) ≤ Q^2 :=
      ramp_le (by positivity) (mem_product.mp (mem_product.mp b).1).2
    rw [abs_mul,← Int.natCast_natAbs n,pc]
    have u : (0:ℤ) < ↑(Q^2:ℕ) := by exact_mod_cast h.bp
    have k : 2*l.1.2*C ≤ (↑(Q^2:ℕ):ℤ) := by
      exact_mod_cast (show 2*l.1.2*C ≤ Q^2 by linear_combination la)
    have j : 2*m.1.2*C ≤ (↑(Q^2:ℕ):ℤ) := by
      exact_mod_cast (show 2*m.1.2*C ≤ Q^2 by linear_combination lb)
    rcases le_total (l.1.2:ℤ) m.1.2 with l0 | l0
    · rw [abs_of_nonpos (sub_nonpos.mpr l0)]
      nlinarith
    · rw [abs_of_nonneg (sub_nonneg.mpr l0)]
      nlinarith
  have z : l.1.2=m.1.2 := by
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp y).resolve_right h.nn)
  have r := sub_eq_zero.mp v
  have x : l.1.1=m.1.1 := by exact_mod_cast (show (l.1.1:ℤ)=m.1.1 from congrFun r 0)
  apply ne
  exact Prod.ext (Prod.ext x z) (Prod.ext
    (by simpa [point,x] using congrFun r 1)
    (by simpa [point,x] using congrFun r 2))

theorem pigeon (h : Pole n D A U p (Q^2)) (pc : n.natAbs=C) (pl : 0 < L) :
    ∃ l ∈ prism C L Q, ∃ m ∈ prism C L Q, point A l-point A m ≠ 0 ∧
      Seven.parallel (Q^2) (point A l-point A m) U := by
  have pq : 0 < Q := Nat.pos_of_ne_zero (by
    intro e
    have := h.bp
    simp [e] at this)
  have pc0 : 0 < C := pc ▸ Int.natAbs_pos.mpr h.nn
  have w (l : Quad) (i : Fin 3) :
      value A U Q l i ∈ Ico 0 (↑(Q^2:ℕ):ℤ) :=
    mem_Ico.mpr ⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩
  obtain ⟨l,a,m,b,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=code A U Q) (prism_count pc0 pl pq) (fun l _ =>
      mem_product.mpr ⟨w l 0,mem_product.mpr ⟨w l 1,w l 2⟩⟩)
  exact ⟨l,a,m,b,sep h pc pc0 a b ne e,_,same e⟩

#print axioms pigeon

end
end Patch

end ThreeCubesResearch.QC
