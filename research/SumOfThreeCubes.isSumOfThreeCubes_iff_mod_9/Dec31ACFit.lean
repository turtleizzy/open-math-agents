import Dec31ACFirst

/-! The retained squarefree product supplies the gradient condition in every rational direction. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

open FX.Mesh
variable {p q r h b₀ : ℕ} {U : Vec}

open Finset
open scoped Classical

variable {I : Finset ℕ} {L : ℕ}
  {T F : ℕ → Vec} {a₀ : ℕ → ℤ}

theorem Records.fit (u : Records I X T F a₀) (h : First R n I X) :
    ∃ s : ℕ, s ∣ baseProduct I ∧ R^50303 < (s:ℤ) ∧ Fit n (recorded I F a₀) s X := by
  let w := fun q => (sz (F q)).toNat
  have pos (q) (e : q ∈ I) : 0 < w q := by
    have := sz_pos (u.note q e).nz
    unfold w
    omega
  have lim (q) (e : q ∈ I) : (w q)^4 ≤ q^3 := by
    apply Int.ofNat_le.mp
    simpa only [w,Nat.cast_pow,Int.toNat_of_nonneg (sz_nonneg _)] using (u.note q e).size
  obtain ⟨s,d,b,r⟩ := aggregate h.free pos lim
  have t : R^50303 < (s:ℤ) := by
    have a := h.big
    exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ (0:ℕ))).mp
      (h.many.trans_le (by exact_mod_cast b))
  have dv := Int.natCast_dvd_natCast.mpr d
  refine ⟨s,d,t,dv.trans h.level,?_,?_⟩
  · rintro _ _ ⟨q,e,rfl,rfl⟩
    exact dv.trans (u.note q e).read
  intro V g
  apply r
  intro q c
  exact (u.note q c).direction (u.close q c) (g _ _ ⟨q,c,rfl,rfl⟩)

theorem First.system (h : First R n I X) (hn : n ≠ 0) :
    ∃ (s : ℕ) (P : Vec → ℤ → Prop), s ∣ baseProduct I ∧ R^50303 < (s:ℤ) ∧
      Small R n P ∧ Fit n P s X ∧ Precision s s := by
  obtain ⟨T,F,a₀,z⟩ := h.records hn
  obtain ⟨s,d,l,g⟩ := z.fit h
  exact ⟨s,_,d,l,z.small h,g,Precision.of_squarefree
    (Int.squarefree_natCast.mpr (h.free.squarefree_of_dvd d))⟩

#print axioms First.system

end
end ThreeCubesResearch.AC
